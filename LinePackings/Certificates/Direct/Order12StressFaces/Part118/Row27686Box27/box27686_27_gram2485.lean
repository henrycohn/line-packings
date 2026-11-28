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
private def box27686_27_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2484_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_27_gram2485_run0 : Option (Grid 12) := box27686_27_gram2485_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2485_run0_eq : (box27686_27_gram2484_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram2485_run0 := by decide +kernel

private theorem box27686_27_gram2485_run : box27686_27_gram2484_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram2485_run0 :=
  box27686_27_gram2485_run0_eq

private def box27686_27_gram2485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2485_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2485_left : Option (Grid 12) := box27686_27_gram2485_leftRows.map Grid.ofRows
private theorem box27686_27_gram2485_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2485_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2485_left := by decide +kernel

private def box27686_27_gram2485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2485_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2485_right : Option (Grid 12) := box27686_27_gram2485_rightRows.map Grid.ofRows
private theorem box27686_27_gram2485_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2485_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2485_right := by decide +kernel

private def box27686_27_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2485_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram2486_run0 : Option (Grid 12) := box27686_27_gram2486_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2486_run0_eq : (box27686_27_gram2485_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram2486_run0 := by decide +kernel

private theorem box27686_27_gram2486_run : box27686_27_gram2485_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram2486_run0 :=
  box27686_27_gram2486_run0_eq

private def box27686_27_gram2486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2486_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2486_left : Option (Grid 12) := box27686_27_gram2486_leftRows.map Grid.ofRows
private theorem box27686_27_gram2486_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2486_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2486_left := by decide +kernel

private def box27686_27_gram2486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2486_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2486_right : Option (Grid 12) := box27686_27_gram2486_rightRows.map Grid.ofRows
private theorem box27686_27_gram2486_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2486_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2486_right := by decide +kernel

private def box27686_27_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2486_left.bind (run row27686Orientation.signs 13 0x7653637287a1705150315471537143a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2487_run0 : Option (Grid 12) := box27686_27_gram2487_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2487_run0_eq : (box27686_27_gram2486_left.bind (run row27686Orientation.signs 13 0x7653637287a1705150315471537143a7507375a1a471a3717031)) = box27686_27_gram2487_run0 := by decide +kernel

private theorem box27686_27_gram2487_run : box27686_27_gram2486_left.bind (run row27686Orientation.signs 13 0x7653637287a1705150315471537143a7507375a1a471a3717031) = box27686_27_gram2487_run0 :=
  box27686_27_gram2487_run0_eq

private def box27686_27_gram2487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2487_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2487_left : Option (Grid 12) := box27686_27_gram2487_leftRows.map Grid.ofRows
private theorem box27686_27_gram2487_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2487_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2487_left := by decide +kernel

private def box27686_27_gram2487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2487_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2487_right : Option (Grid 12) := box27686_27_gram2487_rightRows.map Grid.ofRows
private theorem box27686_27_gram2487_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2487_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2487_right := by decide +kernel

private def box27686_27_gram2488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2487_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073975387a195419731762198a084a0a94061a584938273817321738073a65376539143904363524031327043a787a35273a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2488_run0 : Option (Grid 12) := box27686_27_gram2488_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2488_run0_eq : (box27686_27_gram2487_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073975387a195419731762198a084a0a94061a584938273817321738073a65376539143904363524031327043a787a35273a0736372a072a3715371437170313270)) = box27686_27_gram2488_run0 := by decide +kernel

private def box27686_27_gram2488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2488_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073))).map Grid.toRows)
private def box27686_27_gram2488_run32 : Option (Grid 12) := box27686_27_gram2488_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2488_run32_eq : (box27686_27_gram2488_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073)) = box27686_27_gram2488_run32 := by decide +kernel

private theorem box27686_27_gram2488_run : box27686_27_gram2487_left.bind (run row27686Orientation.signs 52 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073975387a195419731762198a084a0a94061a584938273817321738073a65376539143904363524031327043a787a35273a0736372a072a3715371437170313270) = box27686_27_gram2488_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073975387a195419731762198a084a0a94061a584938273817321738073a65376539143904363524031327043a787a35273a0736372a072a3715371437170313270 box27686_27_gram2488_run0_eq (box27686_27_gram2488_run32_eq)

def box27686_27_gram2488 : Tree 12 := .close 52 0x86b996b898b6967186217621984086b996b898b66175819396718621762184a09840617581938073975387a195419731762198a084a0a94061a584938273817321738073a65376539143904363524031327043a787a35273a0736372a072a3715371437170313270
private theorem box27686_27_gram2488_checked : box27686_27_gram2488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2487_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2488_run (by decide +kernel)

private def box27686_27_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2487_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762186b996b861759671862176219840617581938273975395419731762184a0984061a521738073a65376539143635282a14031327084a743a787a352732173a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2489_run0 : Option (Grid 12) := box27686_27_gram2489_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2489_run0_eq : (box27686_27_gram2487_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762186b996b861759671862176219840617581938273975395419731762184a0984061a521738073a65376539143635282a14031327084a743a787a352732173a0736372a072a3715371437170313270)) = box27686_27_gram2489_run0 := by decide +kernel

private def box27686_27_gram2489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2489_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b6617596718621762186b996b861759671862176219840))).map Grid.toRows)
private def box27686_27_gram2489_run32 : Option (Grid 12) := box27686_27_gram2489_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2489_run32_eq : (box27686_27_gram2489_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b6617596718621762186b996b861759671862176219840)) = box27686_27_gram2489_run32 := by decide +kernel

private theorem box27686_27_gram2489_run : box27686_27_gram2487_right.bind (run row27686Orientation.signs 47 0x826186b996b898b6617596718621762186b996b861759671862176219840617581938273975395419731762184a0984061a521738073a65376539143635282a14031327084a743a787a352732173a0736372a072a3715371437170313270) = box27686_27_gram2489_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b898b6617596718621762186b996b861759671862176219840617581938273975395419731762184a0984061a521738073a65376539143635282a14031327084a743a787a352732173a0736372a072a3715371437170313270 box27686_27_gram2489_run0_eq (box27686_27_gram2489_run32_eq)

def box27686_27_gram2489 : Tree 12 := .close 47 0x826186b996b898b6617596718621762186b996b861759671862176219840617581938273975395419731762184a0984061a521738073a65376539143635282a14031327084a743a787a352732173a0736372a072a3715371437170313270
private theorem box27686_27_gram2489_checked : box27686_27_gram2489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2487_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2489_run (by decide +kernel)

def box27686_27_gram2487 : Tree 12 := .split 13 0x7653637287a1705150315471537143a7507375a1a471a3717031 3 7 (73526531741824) box27686_27_gram2488 box27686_27_gram2489
private theorem box27686_27_gram2487_checked : box27686_27_gram2487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2486_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2487_run box27686_27_gram2487_left_eq box27686_27_gram2487_right_eq box27686_27_gram2488_checked box27686_27_gram2489_checked

private def box27686_27_gram2490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2486_right.bind (run row27686Orientation.signs 14 0x61a5a653765363526320527353713270607275a1a4715471a3717031))).map Grid.toRows)
private def box27686_27_gram2490_run0 : Option (Grid 12) := box27686_27_gram2490_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2490_run0_eq : (box27686_27_gram2486_right.bind (run row27686Orientation.signs 14 0x61a5a653765363526320527353713270607275a1a4715471a3717031)) = box27686_27_gram2490_run0 := by decide +kernel

private theorem box27686_27_gram2490_run : box27686_27_gram2486_right.bind (run row27686Orientation.signs 14 0x61a5a653765363526320527353713270607275a1a4715471a3717031) = box27686_27_gram2490_run0 :=
  box27686_27_gram2490_run0_eq

private def box27686_27_gram2490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2490_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2490_left : Option (Grid 12) := box27686_27_gram2490_leftRows.map Grid.ofRows
private theorem box27686_27_gram2490_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2490_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2490_left := by decide +kernel

private def box27686_27_gram2490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2490_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2490_right : Option (Grid 12) := box27686_27_gram2490_rightRows.map Grid.ofRows
private theorem box27686_27_gram2490_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2490_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2490_right := by decide +kernel

private def box27686_27_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2490_left.bind (run row27686Orientation.signs 19 0x7621617581732173762132a0a2732173914387a1403132a043a787a3a273a073a072a3717031))).map Grid.toRows)
private def box27686_27_gram2491_run0 : Option (Grid 12) := box27686_27_gram2491_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2491_run0_eq : (box27686_27_gram2490_left.bind (run row27686Orientation.signs 19 0x7621617581732173762132a0a2732173914387a1403132a043a787a3a273a073a072a3717031)) = box27686_27_gram2491_run0 := by decide +kernel

private theorem box27686_27_gram2491_run : box27686_27_gram2490_left.bind (run row27686Orientation.signs 19 0x7621617581732173762132a0a2732173914387a1403132a043a787a3a273a073a072a3717031) = box27686_27_gram2491_run0 :=
  box27686_27_gram2491_run0_eq

private def box27686_27_gram2491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2491_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2491_left : Option (Grid 12) := box27686_27_gram2491_leftRows.map Grid.ofRows
private theorem box27686_27_gram2491_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2491_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2491_left := by decide +kernel

private def box27686_27_gram2491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2491_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2491_right : Option (Grid 12) := box27686_27_gram2491_rightRows.map Grid.ofRows
private theorem box27686_27_gram2491_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2491_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2491_right := by decide +kernel

private def box27686_27_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2491_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2492_run0 : Option (Grid 12) := box27686_27_gram2492_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2492_run0_eq : (box27686_27_gram2491_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_27_gram2492_run0 := by decide +kernel

private def box27686_27_gram2492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2492_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759783))).map Grid.toRows)
private def box27686_27_gram2492_run32 : Option (Grid 12) := box27686_27_gram2492_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2492_run32_eq : (box27686_27_gram2492_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759783)) = box27686_27_gram2492_run32 := by decide +kernel

private theorem box27686_27_gram2492_run : box27686_27_gram2491_left.bind (run row27686Orientation.signs 37 0x86b996b898b696759783867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_27_gram2492_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696759783867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371 box27686_27_gram2492_run0_eq (box27686_27_gram2492_run32_eq)

def box27686_27_gram2492 : Tree 12 := .close 37 0x86b996b898b696759783867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_27_gram2492_checked : box27686_27_gram2492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2491_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2492_run (by decide +kernel)

private def box27686_27_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2491_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758671954197317621984086b996b898b6967581732173807397539543914384a1867163715371954132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2493_run0 : Option (Grid 12) := box27686_27_gram2493_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2493_run0_eq : (box27686_27_gram2491_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758671954197317621984086b996b898b6967581732173807397539543914384a1867163715371954132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_27_gram2493_run0 := by decide +kernel

private def box27686_27_gram2493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2493_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867195419731))).map Grid.toRows)
private def box27686_27_gram2493_run32 : Option (Grid 12) := box27686_27_gram2493_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2493_run32_eq : (box27686_27_gram2493_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867195419731)) = box27686_27_gram2493_run32 := by decide +kernel

private theorem box27686_27_gram2493_run : box27686_27_gram2491_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b696758671954197317621984086b996b898b6967581732173807397539543914384a1867163715371954132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_27_gram2493_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b696758671954197317621984086b996b898b6967581732173807397539543914384a1867163715371954132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371 box27686_27_gram2493_run0_eq (box27686_27_gram2493_run32_eq)

def box27686_27_gram2493 : Tree 12 := .close 40 0x63b996b8b39898b696758671954197317621984086b996b898b6967581732173807397539543914384a1867163715371954132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_27_gram2493_checked : box27686_27_gram2493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2491_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2493_run (by decide +kernel)

def box27686_27_gram2491 : Tree 12 := .split 19 0x7621617581732173762132a0a2732173914387a1403132a043a787a3a273a073a072a3717031 1 10 (124242844696180) box27686_27_gram2492 box27686_27_gram2493
private theorem box27686_27_gram2491_checked : box27686_27_gram2491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2490_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2491_run box27686_27_gram2491_left_eq box27686_27_gram2491_right_eq box27686_27_gram2492_checked box27686_27_gram2493_checked

private def box27686_27_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2490_right.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696758671762196b8617521738671762132a06175a2732173762132a098406175a2738173975387a19541762184a032a0974084a7a273817321738073914387a14031327043a787a3a073a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2494_run0 : Option (Grid 12) := box27686_27_gram2494_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2494_run0_eq : (box27686_27_gram2490_right.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696758671762196b8617521738671762132a06175a2732173762132a098406175a2738173975387a19541762184a032a0974084a7a273817321738073914387a14031327043a787a3a073a072a37143717031)) = box27686_27_gram2494_run0 := by decide +kernel

private def box27686_27_gram2494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2494_run0.bind (run row27686Orientation.signs 15 0x96b898b696b898b696b898b696758671762196b8617521738671762132a0))).map Grid.toRows)
private def box27686_27_gram2494_run32 : Option (Grid 12) := box27686_27_gram2494_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2494_run32_eq : (box27686_27_gram2494_run0.bind (run row27686Orientation.signs 15 0x96b898b696b898b696b898b696758671762196b8617521738671762132a0)) = box27686_27_gram2494_run32 := by decide +kernel

private theorem box27686_27_gram2494_run : box27686_27_gram2490_right.bind (run row27686Orientation.signs 47 0x96b898b696b898b696b898b696758671762196b8617521738671762132a06175a2732173762132a098406175a2738173975387a19541762184a032a0974084a7a273817321738073914387a14031327043a787a3a073a072a37143717031) = box27686_27_gram2494_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b696b898b696b898b696758671762196b8617521738671762132a06175a2732173762132a098406175a2738173975387a19541762184a032a0974084a7a273817321738073914387a14031327043a787a3a073a072a37143717031 box27686_27_gram2494_run0_eq (box27686_27_gram2494_run32_eq)

private def box27686_27_gram2494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2494_run32 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2494_left : Option (Grid 12) := box27686_27_gram2494_leftRows.map Grid.ofRows
private theorem box27686_27_gram2494_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2494_run32 0 0 1 10 (124242844696180) false = box27686_27_gram2494_left := by decide +kernel

private def box27686_27_gram2494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2494_run32 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2494_right : Option (Grid 12) := box27686_27_gram2494_rightRows.map Grid.ofRows
private theorem box27686_27_gram2494_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2494_run32 0 0 1 10 (124242844696180) true = box27686_27_gram2494_right := by decide +kernel

private def box27686_27_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2494_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675827381732173975386715371954132a0984096b884a798b69675617587a3a2738173a0738073975387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2495_run0 : Option (Grid 12) := box27686_27_gram2495_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2495_run0_eq : (box27686_27_gram2494_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675827381732173975386715371954132a0984096b884a798b69675617587a3a2738173a0738073975387a175a154a1a471a371)) = box27686_27_gram2495_run0 := by decide +kernel

private theorem box27686_27_gram2495_run : box27686_27_gram2494_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675827381732173975386715371954132a0984096b884a798b69675617587a3a2738173a0738073975387a175a154a1a471a371) = box27686_27_gram2495_run0 :=
  box27686_27_gram2495_run0_eq

def box27686_27_gram2495 : Tree 12 := .close 32 0x81628132826186b996b898b69675827381732173975386715371954132a0984096b884a798b69675617587a3a2738173a0738073975387a175a154a1a471a371
private theorem box27686_27_gram2495_checked : box27686_27_gram2495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2494_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2495_run (by decide +kernel)

private def box27686_27_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2494_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b69675a2738273817321739753867153719541762132a0984096b884a721a798b69675617587a3a2738173a07387a175a154a1a371))).map Grid.toRows)
private def box27686_27_gram2496_run0 : Option (Grid 12) := box27686_27_gram2496_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2496_run0_eq : (box27686_27_gram2494_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b69675a2738273817321739753867153719541762132a0984096b884a721a798b69675617587a3a2738173a07387a175a154a1a371)) = box27686_27_gram2496_run0 := by decide +kernel

private def box27686_27_gram2496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2496_run0.bind (run row27686Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box27686_27_gram2496_run32 : Option (Grid 12) := box27686_27_gram2496_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2496_run32_eq : (box27686_27_gram2496_run0.bind (run row27686Orientation.signs 2 0x81628132)) = box27686_27_gram2496_run32 := by decide +kernel

private theorem box27686_27_gram2496_run : box27686_27_gram2494_right.bind (run row27686Orientation.signs 34 0x81628132826132a086b996b821a798b69675a2738273817321739753867153719541762132a0984096b884a721a798b69675617587a3a2738173a07387a175a154a1a371) = box27686_27_gram2496_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81628132826132a086b996b821a798b69675a2738273817321739753867153719541762132a0984096b884a721a798b69675617587a3a2738173a07387a175a154a1a371 box27686_27_gram2496_run0_eq (box27686_27_gram2496_run32_eq)

def box27686_27_gram2496 : Tree 12 := .close 34 0x81628132826132a086b996b821a798b69675a2738273817321739753867153719541762132a0984096b884a721a798b69675617587a3a2738173a07387a175a154a1a371
private theorem box27686_27_gram2496_checked : box27686_27_gram2496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2494_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2496_run (by decide +kernel)

def box27686_27_gram2494 : Tree 12 := .split 47 0x96b898b696b898b696b898b696758671762196b8617521738671762132a06175a2732173762132a098406175a2738173975387a19541762184a032a0974084a7a273817321738073914387a14031327043a787a3a073a072a37143717031 1 10 (124242844696180) box27686_27_gram2495 box27686_27_gram2496
private theorem box27686_27_gram2494_checked : box27686_27_gram2494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2490_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2494_run box27686_27_gram2494_left_eq box27686_27_gram2494_right_eq box27686_27_gram2495_checked box27686_27_gram2496_checked

def box27686_27_gram2490 : Tree 12 := .split 14 0x61a5a653765363526320527353713270607275a1a4715471a3717031 3 7 (73526531741824) box27686_27_gram2491 box27686_27_gram2494
private theorem box27686_27_gram2490_checked : box27686_27_gram2490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2486_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2490_run box27686_27_gram2490_left_eq box27686_27_gram2490_right_eq box27686_27_gram2491_checked box27686_27_gram2494_checked

def box27686_27_gram2486 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram2487 box27686_27_gram2490
private theorem box27686_27_gram2486_checked : box27686_27_gram2486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2485_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2486_run box27686_27_gram2486_left_eq box27686_27_gram2486_right_eq box27686_27_gram2487_checked box27686_27_gram2490_checked

private def box27686_27_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2485_right.bind (run row27686Orientation.signs 6 0x637243a775a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2497_run0 : Option (Grid 12) := box27686_27_gram2497_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2497_run0_eq : (box27686_27_gram2485_right.bind (run row27686Orientation.signs 6 0x637243a775a154a1a471a371)) = box27686_27_gram2497_run0 := by decide +kernel

private theorem box27686_27_gram2497_run : box27686_27_gram2485_right.bind (run row27686Orientation.signs 6 0x637243a775a154a1a471a371) = box27686_27_gram2497_run0 :=
  box27686_27_gram2497_run0_eq

private def box27686_27_gram2497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2497_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2497_left : Option (Grid 12) := box27686_27_gram2497_leftRows.map Grid.ofRows
private theorem box27686_27_gram2497_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2497_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2497_left := by decide +kernel

private def box27686_27_gram2497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2497_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2497_right : Option (Grid 12) := box27686_27_gram2497_rightRows.map Grid.ofRows
private theorem box27686_27_gram2497_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2497_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2497_right := by decide +kernel

private def box27686_27_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2497_left.bind (run row27686Orientation.signs 20 0x32a05273a0517051503132a0a2736372547153713270a07376535043a07275a1a4715471a3717031))).map Grid.toRows)
private def box27686_27_gram2498_run0 : Option (Grid 12) := box27686_27_gram2498_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2498_run0_eq : (box27686_27_gram2497_left.bind (run row27686Orientation.signs 20 0x32a05273a0517051503132a0a2736372547153713270a07376535043a07275a1a4715471a3717031)) = box27686_27_gram2498_run0 := by decide +kernel

private theorem box27686_27_gram2498_run : box27686_27_gram2497_left.bind (run row27686Orientation.signs 20 0x32a05273a0517051503132a0a2736372547153713270a07376535043a07275a1a4715471a3717031) = box27686_27_gram2498_run0 :=
  box27686_27_gram2498_run0_eq

private def box27686_27_gram2498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2498_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2498_left : Option (Grid 12) := box27686_27_gram2498_leftRows.map Grid.ofRows
private theorem box27686_27_gram2498_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2498_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2498_left := by decide +kernel

private def box27686_27_gram2498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2498_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2498_right : Option (Grid 12) := box27686_27_gram2498_rightRows.map Grid.ofRows
private theorem box27686_27_gram2498_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2498_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2498_right := by decide +kernel

private def box27686_27_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2498_left.bind (run row27686Orientation.signs 30 0x2173762132a06175a27382738173217370519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2499_run0 : Option (Grid 12) := box27686_27_gram2499_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2499_run0_eq : (box27686_27_gram2498_left.bind (run row27686Orientation.signs 30 0x2173762132a06175a27382738173217370519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270)) = box27686_27_gram2499_run0 := by decide +kernel

private theorem box27686_27_gram2499_run : box27686_27_gram2498_left.bind (run row27686Orientation.signs 30 0x2173762132a06175a27382738173217370519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270) = box27686_27_gram2499_run0 :=
  box27686_27_gram2499_run0_eq

private def box27686_27_gram2499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2499_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2499_left : Option (Grid 12) := box27686_27_gram2499_leftRows.map Grid.ofRows
private theorem box27686_27_gram2499_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2499_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2499_left := by decide +kernel

private def box27686_27_gram2499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2499_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2499_right : Option (Grid 12) := box27686_27_gram2499_rightRows.map Grid.ofRows
private theorem box27686_27_gram2499_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2499_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2499_right := by decide +kernel

private def box27686_27_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2499_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b66175a27382738173217396718621762132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2500_run0 : Option (Grid 12) := box27686_27_gram2500_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2500_run0_eq : (box27686_27_gram2499_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b66175a27382738173217396718621762132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371)) = box27686_27_gram2500_run0 := by decide +kernel

private def box27686_27_gram2500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2500_run0.bind (run row27686Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box27686_27_gram2500_run32 : Option (Grid 12) := box27686_27_gram2500_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2500_run32_eq : (box27686_27_gram2500_run0.bind (run row27686Orientation.signs 2 0x81628132)) = box27686_27_gram2500_run32 := by decide +kernel

private theorem box27686_27_gram2500_run : box27686_27_gram2499_left.bind (run row27686Orientation.signs 34 0x81628132826186b996b821a798b66175a27382738173217396718621762132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371) = box27686_27_gram2500_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81628132826186b996b821a798b66175a27382738173217396718621762132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371 box27686_27_gram2500_run0_eq (box27686_27_gram2500_run32_eq)

def box27686_27_gram2500 : Tree 12 := .close 34 0x81628132826186b996b821a798b66175a27382738173217396718621762132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371
private theorem box27686_27_gram2500_checked : box27686_27_gram2500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2499_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2500_run (by decide +kernel)

private def box27686_27_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2499_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663758621762198a086b996b821a798b6617582a3a27381732173807396718621762198a032a0a940617587a382a3a2738173a07380739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2501_run0 : Option (Grid 12) := box27686_27_gram2501_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2501_run0_eq : (box27686_27_gram2499_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663758621762198a086b996b821a798b6617582a3a27381732173807396718621762198a032a0a940617587a382a3a2738173a07380739753954387a175a154a182a1a471a371)) = box27686_27_gram2501_run0 := by decide +kernel

private def box27686_27_gram2501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2501_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637586217621))).map Grid.toRows)
private def box27686_27_gram2501_run32 : Option (Grid 12) := box27686_27_gram2501_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2501_run32_eq : (box27686_27_gram2501_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637586217621)) = box27686_27_gram2501_run32 := by decide +kernel

private theorem box27686_27_gram2501_run : box27686_27_gram2499_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b663758621762198a086b996b821a798b6617582a3a27381732173807396718621762198a032a0a940617587a382a3a2738173a07380739753954387a175a154a182a1a471a371) = box27686_27_gram2501_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b663758621762198a086b996b821a798b6617582a3a27381732173807396718621762198a032a0a940617587a382a3a2738173a07380739753954387a175a154a182a1a471a371 box27686_27_gram2501_run0_eq (box27686_27_gram2501_run32_eq)

def box27686_27_gram2501 : Tree 12 := .close 39 0x63b996b8b39898b663758621762198a086b996b821a798b6617582a3a27381732173807396718621762198a032a0a940617587a382a3a2738173a07380739753954387a175a154a182a1a471a371
private theorem box27686_27_gram2501_checked : box27686_27_gram2501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2499_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2501_run (by decide +kernel)

def box27686_27_gram2499 : Tree 12 := .split 30 0x2173762132a06175a27382738173217370519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270 1 10 (135538463514766) box27686_27_gram2500 box27686_27_gram2501
private theorem box27686_27_gram2499_checked : box27686_27_gram2499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2498_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2499_run box27686_27_gram2499_left_eq box27686_27_gram2499_right_eq box27686_27_gram2500_checked box27686_27_gram2501_checked

private def box27686_27_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2498_right.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_27_gram2502_run0 : Option (Grid 12) := box27686_27_gram2502_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2502_run0_eq : (box27686_27_gram2498_right.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031)) = box27686_27_gram2502_run0 := by decide +kernel

private def box27686_27_gram2502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2502_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a17621))).map Grid.toRows)
private def box27686_27_gram2502_run32 : Option (Grid 12) := box27686_27_gram2502_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2502_run32_eq : (box27686_27_gram2502_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a17621)) = box27686_27_gram2502_run32 := by decide +kernel

private def box27686_27_gram2502_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2502_run32.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6))).map Grid.toRows)
private def box27686_27_gram2502_run64 : Option (Grid 12) := box27686_27_gram2502_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2502_run64_eq : (box27686_27_gram2502_run32.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6)) = box27686_27_gram2502_run64 := by decide +kernel

private def box27686_27_gram2502_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2502_run64.bind (run row27686Orientation.signs 14 0x409884a798b687a396a390a380a3a673a073a65380a2a38287327632))).map Grid.toRows)
private def box27686_27_gram2502_run96 : Option (Grid 12) := box27686_27_gram2502_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2502_run96_eq : (box27686_27_gram2502_run64.bind (run row27686Orientation.signs 14 0x409884a798b687a396a390a380a3a673a073a65380a2a38287327632)) = box27686_27_gram2502_run96 := by decide +kernel

private theorem box27686_27_gram2502_run : box27686_27_gram2498_right.bind (run row27686Orientation.signs 110 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031) = box27686_27_gram2502_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031 box27686_27_gram2502_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a17621 box27686_27_gram2502_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6 box27686_27_gram2502_run64_eq (box27686_27_gram2502_run96_eq)))

def box27686_27_gram2502 : Tree 12 := .close 110 0x409884a798b687a396a390a380a3a673a073a65380a2a382873276328261862186b963b996b8b39898b661758261862186b996b898b69671637182618621762186b996b898b6617582a3967182618621762198a032a086b921a798b6617582a3a27381732173807387a182a196718621762198a032a021a7617582a3a27381732173807387a182a1762132a021a76175a27382738173217387a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031
private theorem box27686_27_gram2502_checked : box27686_27_gram2502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2498_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2502_run (by decide +kernel)

def box27686_27_gram2498 : Tree 12 := .split 20 0x32a05273a0517051503132a0a2736372547153713270a07376535043a07275a1a4715471a3717031 3 7 (73526531741824) box27686_27_gram2499 box27686_27_gram2502
private theorem box27686_27_gram2498_checked : box27686_27_gram2498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2497_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2498_run box27686_27_gram2498_left_eq box27686_27_gram2498_right_eq box27686_27_gram2499_checked box27686_27_gram2502_checked

private def box27686_27_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2497_right.bind (run row27686Orientation.signs 32 0xa37232a0a2732173a37232a06175a273a0515031762132a061a5a27321735073a653765363525341403132a06320321043a782a7a27352732173a073a072607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram2503_run0 : Option (Grid 12) := box27686_27_gram2503_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2503_run0_eq : (box27686_27_gram2497_right.bind (run row27686Orientation.signs 32 0xa37232a0a2732173a37232a06175a273a0515031762132a061a5a27321735073a653765363525341403132a06320321043a782a7a27352732173a073a072607287a175a1a4715471a371537143717031)) = box27686_27_gram2503_run0 := by decide +kernel

private def box27686_27_gram2503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2503_run0.bind (run row27686Orientation.signs 8 0xa37232a0a2732173a37232a06175a273))).map Grid.toRows)
private def box27686_27_gram2503_run32 : Option (Grid 12) := box27686_27_gram2503_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2503_run32_eq : (box27686_27_gram2503_run0.bind (run row27686Orientation.signs 8 0xa37232a0a2732173a37232a06175a273)) = box27686_27_gram2503_run32 := by decide +kernel

private theorem box27686_27_gram2503_run : box27686_27_gram2497_right.bind (run row27686Orientation.signs 40 0xa37232a0a2732173a37232a06175a273a0515031762132a061a5a27321735073a653765363525341403132a06320321043a782a7a27352732173a073a072607287a175a1a4715471a371537143717031) = box27686_27_gram2503_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa37232a0a2732173a37232a06175a273a0515031762132a061a5a27321735073a653765363525341403132a06320321043a782a7a27352732173a073a072607287a175a1a4715471a371537143717031 box27686_27_gram2503_run0_eq (box27686_27_gram2503_run32_eq)

private def box27686_27_gram2503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2503_run32 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2503_left : Option (Grid 12) := box27686_27_gram2503_leftRows.map Grid.ofRows
private theorem box27686_27_gram2503_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2503_run32 0 0 3 7 (73526531741824) false = box27686_27_gram2503_left := by decide +kernel

private def box27686_27_gram2503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2503_run32 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2503_right : Option (Grid 12) := box27686_27_gram2503_rightRows.map Grid.ofRows
private theorem box27686_27_gram2503_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2503_run32 0 0 3 7 (73526531741824) true = box27686_27_gram2503_right := by decide +kernel

private def box27686_27_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2503_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b69675617582a3a273817321739753a372954197318621762132a0984084a721a7617587a382a380a3a273827381732173a07380739143a3724031762132a043a732a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_27_gram2504_run0 : Option (Grid 12) := box27686_27_gram2504_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2504_run0_eq : (box27686_27_gram2503_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b69675617582a3a273817321739753a372954197318621762132a0984084a721a7617587a382a380a3a273827381732173a07380739143a3724031762132a043a732a787a3a2732173a073a072a37153717031)) = box27686_27_gram2504_run0 := by decide +kernel

private def box27686_27_gram2504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2504_run0.bind (run row27686Orientation.signs 16 0x81628132826186b996b821a798b69675617582a3a273817321739753a3729541))).map Grid.toRows)
private def box27686_27_gram2504_run32 : Option (Grid 12) := box27686_27_gram2504_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2504_run32_eq : (box27686_27_gram2504_run0.bind (run row27686Orientation.signs 16 0x81628132826186b996b821a798b69675617582a3a273817321739753a3729541)) = box27686_27_gram2504_run32 := by decide +kernel

private theorem box27686_27_gram2504_run : box27686_27_gram2503_left.bind (run row27686Orientation.signs 48 0x81628132826186b996b821a798b69675617582a3a273817321739753a372954197318621762132a0984084a721a7617587a382a380a3a273827381732173a07380739143a3724031762132a043a732a787a3a2732173a073a072a37153717031) = box27686_27_gram2504_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81628132826186b996b821a798b69675617582a3a273817321739753a372954197318621762132a0984084a721a7617587a382a380a3a273827381732173a07380739143a3724031762132a043a732a787a3a2732173a073a072a37153717031 box27686_27_gram2504_run0_eq (box27686_27_gram2504_run32_eq)

def box27686_27_gram2504 : Tree 12 := .close 48 0x81628132826186b996b821a798b69675617582a3a273817321739753a372954197318621762132a0984084a721a7617587a382a380a3a273827381732173a07380739143a3724031762132a043a732a787a3a2732173a073a072a37153717031
private theorem box27686_27_gram2504_checked : box27686_27_gram2504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2503_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2504_run (by decide +kernel)

private def box27686_27_gram2505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2503_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a3715371437170317621))).map Grid.toRows)
private def box27686_27_gram2505_run0 : Option (Grid 12) := box27686_27_gram2505_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2505_run0_eq : (box27686_27_gram2503_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a3715371437170317621)) = box27686_27_gram2505_run0 := by decide +kernel

private def box27686_27_gram2505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2505_run0.bind (run row27686Orientation.signs 17 0x86212130321086b996b821a798b696758675617587a385a382a38573a27382738173))).map Grid.toRows)
private def box27686_27_gram2505_run32 : Option (Grid 12) := box27686_27_gram2505_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2505_run32_eq : (box27686_27_gram2505_run0.bind (run row27686Orientation.signs 17 0x86212130321086b996b821a798b696758675617587a385a382a38573a27382738173)) = box27686_27_gram2505_run32 := by decide +kernel

private theorem box27686_27_gram2505_run : box27686_27_gram2503_right.bind (run row27686Orientation.signs 49 0x86212130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a3715371437170317621) = box27686_27_gram2505_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86212130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a3715371437170317621 box27686_27_gram2505_run0_eq (box27686_27_gram2505_run32_eq)

def box27686_27_gram2505 : Tree 12 := .close 49 0x86212130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a3715371437170317621
private theorem box27686_27_gram2505_checked : box27686_27_gram2505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2503_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2505_run (by decide +kernel)

def box27686_27_gram2503 : Tree 12 := .split 40 0xa37232a0a2732173a37232a06175a273a0515031762132a061a5a27321735073a653765363525341403132a06320321043a782a7a27352732173a073a072607287a175a1a4715471a371537143717031 3 7 (73526531741824) box27686_27_gram2504 box27686_27_gram2505
private theorem box27686_27_gram2503_checked : box27686_27_gram2503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2497_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2503_run box27686_27_gram2503_left_eq box27686_27_gram2503_right_eq box27686_27_gram2504_checked box27686_27_gram2505_checked

def box27686_27_gram2497 : Tree 12 := .split 6 0x637243a775a154a1a471a371 1 7 (-39416545444152) box27686_27_gram2498 box27686_27_gram2503
private theorem box27686_27_gram2497_checked : box27686_27_gram2497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2485_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2497_run box27686_27_gram2497_left_eq box27686_27_gram2497_right_eq box27686_27_gram2498_checked box27686_27_gram2503_checked

def box27686_27_gram2485 : Tree 12 := .split 2 0x32707031 1 10 (129890654105473) box27686_27_gram2486 box27686_27_gram2497
theorem box27686_27_gram2485_checked : box27686_27_gram2485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2484_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2485_run box27686_27_gram2485_left_eq box27686_27_gram2485_right_eq box27686_27_gram2486_checked box27686_27_gram2497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
