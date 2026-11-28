module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2636_run : box27686_28_gram2635_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2635_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2635_left

private def box27686_28_gram2636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2635_left 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2636_left : Option (Grid 12) := box27686_28_gram2636_leftRows.map Grid.ofRows
private theorem box27686_28_gram2636_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2635_left 0 0 1 7 (-39887057426491) false = box27686_28_gram2636_left := by decide +kernel

private def box27686_28_gram2636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2635_left 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2636_right : Option (Grid 12) := box27686_28_gram2636_rightRows.map Grid.ofRows
private theorem box27686_28_gram2636_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2635_left 0 0 1 7 (-39887057426491) true = box27686_28_gram2636_right := by decide +kernel

private def box27686_28_gram2637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2636_left.bind (run row27686Orientation.signs 12 0x76537051503163725471537143a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2637_run0 : Option (Grid 12) := box27686_28_gram2637_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2637_run0_eq : (box27686_28_gram2636_left.bind (run row27686Orientation.signs 12 0x76537051503163725471537143a7507375a1a471a3717031)) = box27686_28_gram2637_run0 := by decide +kernel

private theorem box27686_28_gram2637_run : box27686_28_gram2636_left.bind (run row27686Orientation.signs 12 0x76537051503163725471537143a7507375a1a471a3717031) = box27686_28_gram2637_run0 :=
  box27686_28_gram2637_run0_eq

private def box27686_28_gram2637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2637_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2637_left : Option (Grid 12) := box27686_28_gram2637_leftRows.map Grid.ofRows
private theorem box27686_28_gram2637_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2637_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2637_left := by decide +kernel

private def box27686_28_gram2637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2637_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2637_right : Option (Grid 12) := box27686_28_gram2637_rightRows.map Grid.ofRows
private theorem box27686_28_gram2637_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2637_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2637_right := by decide +kernel

private def box27686_28_gram2638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2637_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a182a195419731762198a084a0a94061a58493a2738273817321738073a65376539143635287a14031327043a787a35273a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2638_run0 : Option (Grid 12) := box27686_28_gram2638_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2638_run0_eq : (box27686_28_gram2637_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a182a195419731762198a084a0a94061a58493a2738273817321738073a65376539143635287a14031327043a787a35273a0736372a072a3715371437170313270)) = box27686_28_gram2638_run0 := by decide +kernel

private def box27686_28_gram2638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2638_run0.bind (run row27686Orientation.signs 28 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a1))).map Grid.toRows)
private def box27686_28_gram2638_run32 : Option (Grid 12) := box27686_28_gram2638_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2638_run32_eq : (box27686_28_gram2638_run0.bind (run row27686Orientation.signs 28 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a1)) = box27686_28_gram2638_run32 := by decide +kernel

private theorem box27686_28_gram2638_run : box27686_28_gram2637_left.bind (run row27686Orientation.signs 60 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a182a195419731762198a084a0a94061a58493a2738273817321738073a65376539143635287a14031327043a787a35273a0736372a072a3715371437170313270) = box27686_28_gram2638_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a182a195419731762198a084a0a94061a58493a2738273817321738073a65376539143635287a14031327043a787a35273a0736372a072a3715371437170313270 box27686_28_gram2638_run0_eq (box27686_28_gram2638_run32_eq)

def box27686_28_gram2638 : Tree 12 := .close 60 0x2186617575a382a3a273a3828261762186b996b898b6617596718621762186b996b8617581939671862176219840617581938073975387a182a195419731762198a084a0a94061a58493a2738273817321738073a65376539143635287a14031327043a787a35273a0736372a072a3715371437170313270
private theorem box27686_28_gram2638_checked : box27686_28_gram2638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2637_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2638_run (by decide +kernel)

private def box27686_28_gram2639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2637_right.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5819380739753765387a195419731a62198a084a0a94061a58493a27321738073a653914363524031327043a787a35273a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2639_run0 : Option (Grid 12) := box27686_28_gram2639_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2639_run0_eq : (box27686_28_gram2637_right.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5819380739753765387a195419731a62198a084a0a94061a58493a27321738073a653914363524031327043a787a35273a0736372a072a3715371437170313270)) = box27686_28_gram2639_run0 := by decide +kernel

private def box27686_28_gram2639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2639_run0.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5))).map Grid.toRows)
private def box27686_28_gram2639_run32 : Option (Grid 12) := box27686_28_gram2639_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2639_run32_eq : (box27686_28_gram2639_run0.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5)) = box27686_28_gram2639_run32 := by decide +kernel

private def box27686_28_gram2639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2639_run32.bind (run row27686Orientation.signs 5 0x2186617575a382a3a273))).map Grid.toRows)
private def box27686_28_gram2639_run64 : Option (Grid 12) := box27686_28_gram2639_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2639_run64_eq : (box27686_28_gram2639_run32.bind (run row27686Orientation.signs 5 0x2186617575a382a3a273)) = box27686_28_gram2639_run64 := by decide +kernel

private theorem box27686_28_gram2639_run : box27686_28_gram2637_right.bind (run row27686Orientation.signs 69 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5819380739753765387a195419731a62198a084a0a94061a58493a27321738073a653914363524031327043a787a35273a0736372a072a3715371437170313270) = box27686_28_gram2639_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5819380739753765387a195419731a62198a084a0a94061a58493a27321738073a653914363524031327043a787a35273a0736372a072a3715371437170313270 box27686_28_gram2639_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5 box27686_28_gram2639_run32_eq (box27686_28_gram2639_run64_eq))

def box27686_28_gram2639 : Tree 12 := .close 69 0x2186617575a382a3a2738173a382873282618621762186b996b898b661759671826186217621984086b996b8617596718621762184a09840617581938273807387a1762184a0984061a5819380739753765387a195419731a62198a084a0a94061a58493a27321738073a653914363524031327043a787a35273a0736372a072a3715371437170313270
private theorem box27686_28_gram2639_checked : box27686_28_gram2639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2637_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2639_run (by decide +kernel)

def box27686_28_gram2637 : Tree 12 := .split 12 0x76537051503163725471537143a7507375a1a471a3717031 3 7 (73883828969325) box27686_28_gram2638 box27686_28_gram2639
private theorem box27686_28_gram2637_checked : box27686_28_gram2637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2636_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2637_run box27686_28_gram2637_left_eq box27686_28_gram2637_right_eq box27686_28_gram2638_checked box27686_28_gram2639_checked

private def box27686_28_gram2640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2636_right.bind (run row27686Orientation.signs 14 0x61a5a653765363526320527353713270607275a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2640_run0 : Option (Grid 12) := box27686_28_gram2640_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2640_run0_eq : (box27686_28_gram2636_right.bind (run row27686Orientation.signs 14 0x61a5a653765363526320527353713270607275a1a471a37143717031)) = box27686_28_gram2640_run0 := by decide +kernel

private theorem box27686_28_gram2640_run : box27686_28_gram2636_right.bind (run row27686Orientation.signs 14 0x61a5a653765363526320527353713270607275a1a471a37143717031) = box27686_28_gram2640_run0 :=
  box27686_28_gram2640_run0_eq

private def box27686_28_gram2640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2640_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2640_left : Option (Grid 12) := box27686_28_gram2640_leftRows.map Grid.ofRows
private theorem box27686_28_gram2640_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2640_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2640_left := by decide +kernel

private def box27686_28_gram2640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2640_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2640_right : Option (Grid 12) := box27686_28_gram2640_rightRows.map Grid.ofRows
private theorem box27686_28_gram2640_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2640_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2640_right := by decide +kernel

private def box27686_28_gram2641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2640_left.bind (run row27686Orientation.signs 24 0x762161752173762132a06175a273817387a1762132a0a27381732173914387a14031327043a787a3a073a072a3717031))).map Grid.toRows)
private def box27686_28_gram2641_run0 : Option (Grid 12) := box27686_28_gram2641_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2641_run0_eq : (box27686_28_gram2640_left.bind (run row27686Orientation.signs 24 0x762161752173762132a06175a273817387a1762132a0a27381732173914387a14031327043a787a3a073a072a3717031)) = box27686_28_gram2641_run0 := by decide +kernel

private theorem box27686_28_gram2641_run : box27686_28_gram2640_left.bind (run row27686Orientation.signs 24 0x762161752173762132a06175a273817387a1762132a0a27381732173914387a14031327043a787a3a073a072a3717031) = box27686_28_gram2641_run0 :=
  box27686_28_gram2641_run0_eq

private def box27686_28_gram2641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2641_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2641_left : Option (Grid 12) := box27686_28_gram2641_leftRows.map Grid.ofRows
private theorem box27686_28_gram2641_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2641_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2641_left := by decide +kernel

private def box27686_28_gram2641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2641_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2641_right : Option (Grid 12) := box27686_28_gram2641_rightRows.map Grid.ofRows
private theorem box27686_28_gram2641_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2641_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2641_right := by decide +kernel

private def box27686_28_gram2642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2641_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758173975387a1867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2642_run0 : Option (Grid 12) := box27686_28_gram2642_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2642_run0_eq : (box27686_28_gram2641_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758173975387a1867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_28_gram2642_run0 := by decide +kernel

private def box27686_28_gram2642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2642_run0.bind (run row27686Orientation.signs 11 0x70627681608186b996b898b6967561758173975387a1))).map Grid.toRows)
private def box27686_28_gram2642_run32 : Option (Grid 12) := box27686_28_gram2642_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2642_run32_eq : (box27686_28_gram2642_run0.bind (run row27686Orientation.signs 11 0x70627681608186b996b898b6967561758173975387a1)) = box27686_28_gram2642_run32 := by decide +kernel

private theorem box27686_28_gram2642_run : box27686_28_gram2641_left.bind (run row27686Orientation.signs 43 0x70627681608186b996b898b6967561758173975387a1867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_28_gram2642_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x70627681608186b996b898b6967561758173975387a1867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371 box27686_28_gram2642_run0_eq (box27686_28_gram2642_run32_eq)

def box27686_28_gram2642 : Tree 12 := .close 43 0x70627681608186b996b898b6967561758173975387a1867195417621984096b898b696758173217380739753914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_28_gram2642_checked : box27686_28_gram2642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2641_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2642_run (by decide +kernel)

private def box27686_28_gram2643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2641_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759541973186217621984096b882a798b69675827381732173807397539543914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2643_run0 : Option (Grid 12) := box27686_28_gram2643_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2643_run0_eq : (box27686_28_gram2641_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759541973186217621984096b882a798b69675827381732173807397539543914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_28_gram2643_run0 := by decide +kernel

private def box27686_28_gram2643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2643_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6967561759541973186217621))).map Grid.toRows)
private def box27686_28_gram2643_run32 : Option (Grid 12) := box27686_28_gram2643_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2643_run32_eq : (box27686_28_gram2643_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6967561759541973186217621)) = box27686_28_gram2643_run32 := by decide +kernel

private theorem box27686_28_gram2643_run : box27686_28_gram2641_right.bind (run row27686Orientation.signs 42 0x826186b996b898b6967561759541973186217621984096b882a798b69675827381732173807397539543914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_28_gram2643_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b6967561759541973186217621984096b882a798b69675827381732173807397539543914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371 box27686_28_gram2643_run0_eq (box27686_28_gram2643_run32_eq)

def box27686_28_gram2643 : Tree 12 := .close 42 0x826186b996b898b6967561759541973186217621984096b882a798b69675827381732173807397539543914384a1867153719541403132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_28_gram2643_checked : box27686_28_gram2643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2641_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2643_run (by decide +kernel)

def box27686_28_gram2641 : Tree 12 := .split 24 0x762161752173762132a06175a273817387a1762132a0a27381732173914387a14031327043a787a3a073a072a3717031 1 10 (124597981196696) box27686_28_gram2642 box27686_28_gram2643
private theorem box27686_28_gram2641_checked : box27686_28_gram2641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2640_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2641_run box27686_28_gram2641_left_eq box27686_28_gram2641_right_eq box27686_28_gram2642_checked box27686_28_gram2643_checked

private def box27686_28_gram2644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2640_right.bind (run row27686Orientation.signs 30 0x86716175762161752173762132a06175a273762198a032a0a9409740a273817321738073914387a1403132a043a787a3a273a073a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2644_run0 : Option (Grid 12) := box27686_28_gram2644_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2644_run0_eq : (box27686_28_gram2640_right.bind (run row27686Orientation.signs 30 0x86716175762161752173762132a06175a273762198a032a0a9409740a273817321738073914387a1403132a043a787a3a273a073a072a37143717031)) = box27686_28_gram2644_run0 := by decide +kernel

private theorem box27686_28_gram2644_run : box27686_28_gram2640_right.bind (run row27686Orientation.signs 30 0x86716175762161752173762132a06175a273762198a032a0a9409740a273817321738073914387a1403132a043a787a3a273a073a072a37143717031) = box27686_28_gram2644_run0 :=
  box27686_28_gram2644_run0_eq

private def box27686_28_gram2644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2644_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2644_left : Option (Grid 12) := box27686_28_gram2644_leftRows.map Grid.ofRows
private theorem box27686_28_gram2644_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2644_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2644_left := by decide +kernel

private def box27686_28_gram2644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2644_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2644_right : Option (Grid 12) := box27686_28_gram2644_rightRows.map Grid.ofRows
private theorem box27686_28_gram2644_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2644_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2644_right := by decide +kernel

private def box27686_28_gram2645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2644_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867195417621984086b996b898b696758173217380739753914384a1867153719541403132a0984096b884a743a7617587a3a273817387a175a154a1a371))).map Grid.toRows)
private def box27686_28_gram2645_run0 : Option (Grid 12) := box27686_28_gram2645_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2645_run0_eq : (box27686_28_gram2644_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867195417621984086b996b898b696758173217380739753914384a1867153719541403132a0984096b884a743a7617587a3a273817387a175a154a1a371)) = box27686_28_gram2645_run0 := by decide +kernel

private def box27686_28_gram2645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2645_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_28_gram2645_run32 : Option (Grid 12) := box27686_28_gram2645_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2645_run32_eq : (box27686_28_gram2645_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_28_gram2645_run32 := by decide +kernel

private theorem box27686_28_gram2645_run : box27686_28_gram2644_left.bind (run row27686Orientation.signs 35 0x86b996b898b69675867195417621984086b996b898b696758173217380739753914384a1867153719541403132a0984096b884a743a7617587a3a273817387a175a154a1a371) = box27686_28_gram2645_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b69675867195417621984086b996b898b696758173217380739753914384a1867153719541403132a0984096b884a743a7617587a3a273817387a175a154a1a371 box27686_28_gram2645_run0_eq (box27686_28_gram2645_run32_eq)

def box27686_28_gram2645 : Tree 12 := .close 35 0x86b996b898b69675867195417621984086b996b898b696758173217380739753914384a1867153719541403132a0984096b884a743a7617587a3a273817387a175a154a1a371
private theorem box27686_28_gram2645_checked : box27686_28_gram2645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2644_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2645_run (by decide +kernel)

private def box27686_28_gram2646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2644_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b696756175a27381732173807397539543914387a184a18671537195414031762132a0984096b884a743a721a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2646_run0 : Option (Grid 12) := box27686_28_gram2646_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2646_run0_eq : (box27686_28_gram2644_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b696756175a27381732173807397539543914387a184a18671537195414031762132a0984096b884a743a721a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_28_gram2646_run0 := by decide +kernel

private def box27686_28_gram2646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2646_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b69675))).map Grid.toRows)
private def box27686_28_gram2646_run32 : Option (Grid 12) := box27686_28_gram2646_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2646_run32_eq : (box27686_28_gram2646_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b69675)) = box27686_28_gram2646_run32 := by decide +kernel

private theorem box27686_28_gram2646_run : box27686_28_gram2644_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b696756175a27381732173807397539543914387a184a18671537195414031762132a0984096b884a743a721a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_28_gram2646_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b696756175a27381732173807397539543914387a184a18671537195414031762132a0984096b884a743a721a7617587a3a2738173a073807387a175a154a1a471a371 box27686_28_gram2646_run0_eq (box27686_28_gram2646_run32_eq)

def box27686_28_gram2646 : Tree 12 := .close 49 0x63b996b8b39898b69675975386716371954176219840974086b996b821a798b696756175a27381732173807397539543914387a184a18671537195414031762132a0984096b884a743a721a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_28_gram2646_checked : box27686_28_gram2646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2644_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2646_run (by decide +kernel)

def box27686_28_gram2644 : Tree 12 := .split 30 0x86716175762161752173762132a06175a273762198a032a0a9409740a273817321738073914387a1403132a043a787a3a273a073a072a37143717031 1 10 (124597981196696) box27686_28_gram2645 box27686_28_gram2646
private theorem box27686_28_gram2644_checked : box27686_28_gram2644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2640_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2644_run box27686_28_gram2644_left_eq box27686_28_gram2644_right_eq box27686_28_gram2645_checked box27686_28_gram2646_checked

def box27686_28_gram2640 : Tree 12 := .split 14 0x61a5a653765363526320527353713270607275a1a471a37143717031 3 7 (73883828969325) box27686_28_gram2641 box27686_28_gram2644
private theorem box27686_28_gram2640_checked : box27686_28_gram2640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2636_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2640_run box27686_28_gram2640_left_eq box27686_28_gram2640_right_eq box27686_28_gram2641_checked box27686_28_gram2644_checked

def box27686_28_gram2636 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram2637 box27686_28_gram2640
theorem box27686_28_gram2636_checked : box27686_28_gram2636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2635_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2636_run box27686_28_gram2636_left_eq box27686_28_gram2636_right_eq box27686_28_gram2637_checked box27686_28_gram2640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
