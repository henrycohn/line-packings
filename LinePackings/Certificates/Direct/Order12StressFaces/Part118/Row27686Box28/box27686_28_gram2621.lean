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
private def box27686_28_gram2621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2605_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_28_gram2621_run0 : Option (Grid 12) := box27686_28_gram2621_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2621_run0_eq : (box27686_28_gram2605_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_28_gram2621_run0 := by decide +kernel

private theorem box27686_28_gram2621_run : box27686_28_gram2605_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_28_gram2621_run0 :=
  box27686_28_gram2621_run0_eq

private def box27686_28_gram2621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2621_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2621_left : Option (Grid 12) := box27686_28_gram2621_leftRows.map Grid.ofRows
private theorem box27686_28_gram2621_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2621_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2621_left := by decide +kernel

private def box27686_28_gram2621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2621_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2621_right : Option (Grid 12) := box27686_28_gram2621_rightRows.map Grid.ofRows
private theorem box27686_28_gram2621_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2621_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2621_right := by decide +kernel

private def box27686_28_gram2622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2621_left.bind (run row27686Orientation.signs 5 0x507375a1a47132717031))).map Grid.toRows)
private def box27686_28_gram2622_run0 : Option (Grid 12) := box27686_28_gram2622_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2622_run0_eq : (box27686_28_gram2621_left.bind (run row27686Orientation.signs 5 0x507375a1a47132717031)) = box27686_28_gram2622_run0 := by decide +kernel

private theorem box27686_28_gram2622_run : box27686_28_gram2621_left.bind (run row27686Orientation.signs 5 0x507375a1a47132717031) = box27686_28_gram2622_run0 :=
  box27686_28_gram2622_run0_eq

private def box27686_28_gram2622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2622_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2622_left : Option (Grid 12) := box27686_28_gram2622_leftRows.map Grid.ofRows
private theorem box27686_28_gram2622_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2622_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2622_left := by decide +kernel

private def box27686_28_gram2622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2622_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2622_right : Option (Grid 12) := box27686_28_gram2622_rightRows.map Grid.ofRows
private theorem box27686_28_gram2622_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2622_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2622_right := by decide +kernel

private def box27686_28_gram2623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2622_left.bind (run row27686Orientation.signs 17 0x6372765363728193984021738073914350314031327084a743a787a3a37153717031))).map Grid.toRows)
private def box27686_28_gram2623_run0 : Option (Grid 12) := box27686_28_gram2623_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2623_run0_eq : (box27686_28_gram2622_left.bind (run row27686Orientation.signs 17 0x6372765363728193984021738073914350314031327084a743a787a3a37153717031)) = box27686_28_gram2623_run0 := by decide +kernel

private theorem box27686_28_gram2623_run : box27686_28_gram2622_left.bind (run row27686Orientation.signs 17 0x6372765363728193984021738073914350314031327084a743a787a3a37153717031) = box27686_28_gram2623_run0 :=
  box27686_28_gram2623_run0_eq

private def box27686_28_gram2623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2623_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2623_left : Option (Grid 12) := box27686_28_gram2623_leftRows.map Grid.ofRows
private theorem box27686_28_gram2623_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2623_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2623_left := by decide +kernel

private def box27686_28_gram2623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2623_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2623_right : Option (Grid 12) := box27686_28_gram2623_rightRows.map Grid.ofRows
private theorem box27686_28_gram2623_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2623_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2623_right := by decide +kernel

private def box27686_28_gram2624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2623_left.bind (run row27686Orientation.signs 32 0x862121a086b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537143a79783a27382735273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2624_run0 : Option (Grid 12) := box27686_28_gram2624_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2624_run0_eq : (box27686_28_gram2623_left.bind (run row27686Orientation.signs 32 0x862121a086b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537143a79783a27382735273807387a175a1a471a371a051)) = box27686_28_gram2624_run0 := by decide +kernel

private def box27686_28_gram2624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2624_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_28_gram2624_run32 : Option (Grid 12) := box27686_28_gram2624_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2624_run32_eq : (box27686_28_gram2624_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_28_gram2624_run32 := by decide +kernel

private theorem box27686_28_gram2624_run : box27686_28_gram2623_left.bind (run row27686Orientation.signs 33 0x862121a086b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537143a79783a27382735273807387a175a1a471a371a051) = box27686_28_gram2624_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862121a086b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537143a79783a27382735273807387a175a1a471a371a051 box27686_28_gram2624_run0_eq (box27686_28_gram2624_run32_eq)

def box27686_28_gram2624 : Tree 12 := .close 33 0x862121a086b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537143a79783a27382735273807387a175a1a471a371a051
private theorem box27686_28_gram2624_checked : box27686_28_gram2624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2623_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2624_run (by decide +kernel)

private def box27686_28_gram2625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2623_right.bind (run row27686Orientation.signs 32 0x8162826186b996b8967561758273984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a75273a073807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2625_run0 : Option (Grid 12) := box27686_28_gram2625_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2625_run0_eq : (box27686_28_gram2623_right.bind (run row27686Orientation.signs 32 0x8162826186b996b8967561758273984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a75273a073807387a175a182a1a471a371a051)) = box27686_28_gram2625_run0 := by decide +kernel

private def box27686_28_gram2625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2625_run0.bind (run row27686Orientation.signs 3 0x8162826186b9))).map Grid.toRows)
private def box27686_28_gram2625_run32 : Option (Grid 12) := box27686_28_gram2625_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2625_run32_eq : (box27686_28_gram2625_run0.bind (run row27686Orientation.signs 3 0x8162826186b9)) = box27686_28_gram2625_run32 := by decide +kernel

private theorem box27686_28_gram2625_run : box27686_28_gram2623_right.bind (run row27686Orientation.signs 35 0x8162826186b996b8967561758273984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a75273a073807387a175a182a1a471a371a051) = box27686_28_gram2625_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8162826186b996b8967561758273984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a75273a073807387a175a182a1a471a371a051 box27686_28_gram2625_run0_eq (box27686_28_gram2625_run32_eq)

def box27686_28_gram2625 : Tree 12 := .close 35 0x8162826186b996b8967561758273984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a75273a073807387a175a182a1a471a371a051
private theorem box27686_28_gram2625_checked : box27686_28_gram2625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2623_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2625_run (by decide +kernel)

def box27686_28_gram2623 : Tree 12 := .split 17 0x6372765363728193984021738073914350314031327084a743a787a3a37153717031 1 10 (135870877542342) box27686_28_gram2624 box27686_28_gram2625
private theorem box27686_28_gram2623_checked : box27686_28_gram2623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2622_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2623_run box27686_28_gram2623_left_eq box27686_28_gram2623_right_eq box27686_28_gram2624_checked box27686_28_gram2625_checked

private def box27686_28_gram2626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2622_right.bind (run row27686Orientation.signs 24 0x81936352984021305273807391436372543150314031327084a743a787a376536372a371537132717051753170313270))).map Grid.toRows)
private def box27686_28_gram2626_run0 : Option (Grid 12) := box27686_28_gram2626_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2626_run0_eq : (box27686_28_gram2622_right.bind (run row27686Orientation.signs 24 0x81936352984021305273807391436372543150314031327084a743a787a376536372a371537132717051753170313270)) = box27686_28_gram2626_run0 := by decide +kernel

private theorem box27686_28_gram2626_run : box27686_28_gram2622_right.bind (run row27686Orientation.signs 24 0x81936352984021305273807391436372543150314031327084a743a787a376536372a371537132717051753170313270) = box27686_28_gram2626_run0 :=
  box27686_28_gram2626_run0_eq

private def box27686_28_gram2626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2626_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2626_left : Option (Grid 12) := box27686_28_gram2626_leftRows.map Grid.ofRows
private theorem box27686_28_gram2626_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2626_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2626_left := by decide +kernel

private def box27686_28_gram2626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2626_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2626_right : Option (Grid 12) := box27686_28_gram2626_rightRows.map Grid.ofRows
private theorem box27686_28_gram2626_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2626_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2626_right := by decide +kernel

private def box27686_28_gram2627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2626_left.bind (run row27686Orientation.signs 28 0x86b996b898b69675957197418621762196b861a5819398439143a621862184a082a021a043a761a5a2738073a65387a175a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2627_run0 : Option (Grid 12) := box27686_28_gram2627_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2627_run0_eq : (box27686_28_gram2626_left.bind (run row27686Orientation.signs 28 0x86b996b898b69675957197418621762196b861a5819398439143a621862184a082a021a043a761a5a2738073a65387a175a1a471a371a051)) = box27686_28_gram2627_run0 := by decide +kernel

private theorem box27686_28_gram2627_run : box27686_28_gram2626_left.bind (run row27686Orientation.signs 28 0x86b996b898b69675957197418621762196b861a5819398439143a621862184a082a021a043a761a5a2738073a65387a175a1a471a371a051) = box27686_28_gram2627_run0 :=
  box27686_28_gram2627_run0_eq

def box27686_28_gram2627 : Tree 12 := .close 28 0x86b996b898b69675957197418621762196b861a5819398439143a621862184a082a021a043a761a5a2738073a65387a175a1a471a371a051
private theorem box27686_28_gram2627_checked : box27686_28_gram2627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2626_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2627_run (by decide +kernel)

private def box27686_28_gram2628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2626_right.bind (run row27686Orientation.signs 32 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a451a051))).map Grid.toRows)
private def box27686_28_gram2628_run0 : Option (Grid 12) := box27686_28_gram2628_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2628_run0_eq : (box27686_28_gram2626_right.bind (run row27686Orientation.signs 32 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a451a051)) = box27686_28_gram2628_run0 := by decide +kernel

private def box27686_28_gram2628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2628_run0.bind (run row27686Orientation.signs 32 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a0))).map Grid.toRows)
private def box27686_28_gram2628_run32 : Option (Grid 12) := box27686_28_gram2628_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2628_run32_eq : (box27686_28_gram2628_run0.bind (run row27686Orientation.signs 32 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a0)) = box27686_28_gram2628_run32 := by decide +kernel

private theorem box27686_28_gram2628_run : box27686_28_gram2626_right.bind (run row27686Orientation.signs 64 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a451a051) = box27686_28_gram2628_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a451a051 box27686_28_gram2628_run0_eq (box27686_28_gram2628_run32_eq)

def box27686_28_gram2628 : Tree 12 := .close 64 0x716575a37682a3826182873287a182618621762182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a451a051
private theorem box27686_28_gram2628_checked : box27686_28_gram2628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2626_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2628_run (by decide +kernel)

def box27686_28_gram2626 : Tree 12 := .split 24 0x81936352984021305273807391436372543150314031327084a743a787a376536372a371537132717051753170313270 1 10 (135870877542342) box27686_28_gram2627 box27686_28_gram2628
private theorem box27686_28_gram2626_checked : box27686_28_gram2626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2622_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2626_run box27686_28_gram2626_left_eq box27686_28_gram2626_right_eq box27686_28_gram2627_checked box27686_28_gram2628_checked

def box27686_28_gram2622 : Tree 12 := .split 5 0x507375a1a47132717031 3 7 (85645644171039) box27686_28_gram2623 box27686_28_gram2626
private theorem box27686_28_gram2622_checked : box27686_28_gram2622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2621_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2622_run box27686_28_gram2622_left_eq box27686_28_gram2622_right_eq box27686_28_gram2623_checked box27686_28_gram2626_checked

private def box27686_28_gram2629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2621_right.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_28_gram2629_run0 : Option (Grid 12) := box27686_28_gram2629_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2629_run0_eq : (box27686_28_gram2621_right.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_28_gram2629_run0 := by decide +kernel

private theorem box27686_28_gram2629_run : box27686_28_gram2621_right.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_28_gram2629_run0 :=
  box27686_28_gram2629_run0_eq

private def box27686_28_gram2629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2629_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2629_left : Option (Grid 12) := box27686_28_gram2629_leftRows.map Grid.ofRows
private theorem box27686_28_gram2629_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2629_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2629_left := by decide +kernel

private def box27686_28_gram2629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2629_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2629_right : Option (Grid 12) := box27686_28_gram2629_rightRows.map Grid.ofRows
private theorem box27686_28_gram2629_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2629_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2629_right := by decide +kernel

private def box27686_28_gram2630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2629_left.bind (run row27686Orientation.signs 24 0x819363529571973198a0a940527321738073914363724031327043a732a787a3a07376536372a072a371537170313270))).map Grid.toRows)
private def box27686_28_gram2630_run0 : Option (Grid 12) := box27686_28_gram2630_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2630_run0_eq : (box27686_28_gram2629_left.bind (run row27686Orientation.signs 24 0x819363529571973198a0a940527321738073914363724031327043a732a787a3a07376536372a072a371537170313270)) = box27686_28_gram2630_run0 := by decide +kernel

private theorem box27686_28_gram2630_run : box27686_28_gram2629_left.bind (run row27686Orientation.signs 24 0x819363529571973198a0a940527321738073914363724031327043a732a787a3a07376536372a072a371537170313270) = box27686_28_gram2630_run0 :=
  box27686_28_gram2630_run0_eq

private def box27686_28_gram2630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2630_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2630_left : Option (Grid 12) := box27686_28_gram2630_leftRows.map Grid.ofRows
private theorem box27686_28_gram2630_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2630_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2630_left := by decide +kernel

private def box27686_28_gram2630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2630_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2630_right : Option (Grid 12) := box27686_28_gram2630_rightRows.map Grid.ofRows
private theorem box27686_28_gram2630_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2630_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2630_right := by decide +kernel

private def box27686_28_gram2631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2630_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896756175973186217621984061a58493819382738073765391439043957184714031a621984084a743a761a587a3a273a65387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram2631_run0 : Option (Grid 12) := box27686_28_gram2631_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2631_run0_eq : (box27686_28_gram2630_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896756175973186217621984061a58493819382738073765391439043957184714031a621984084a743a761a587a3a273a65387a175a1a471a371)) = box27686_28_gram2631_run0 := by decide +kernel

private def box27686_28_gram2631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2631_run0.bind (run row27686Orientation.signs 3 0x98b696718621))).map Grid.toRows)
private def box27686_28_gram2631_run32 : Option (Grid 12) := box27686_28_gram2631_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2631_run32_eq : (box27686_28_gram2631_run0.bind (run row27686Orientation.signs 3 0x98b696718621)) = box27686_28_gram2631_run32 := by decide +kernel

private theorem box27686_28_gram2631_run : box27686_28_gram2630_left.bind (run row27686Orientation.signs 35 0x98b696718621762186b996b896756175973186217621984061a58493819382738073765391439043957184714031a621984084a743a761a587a3a273a65387a175a1a471a371) = box27686_28_gram2631_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b696718621762186b996b896756175973186217621984061a58493819382738073765391439043957184714031a621984084a743a761a587a3a273a65387a175a1a471a371 box27686_28_gram2631_run0_eq (box27686_28_gram2631_run32_eq)

def box27686_28_gram2631 : Tree 12 := .close 35 0x98b696718621762186b996b896756175973186217621984061a58493819382738073765391439043957184714031a621984084a743a761a587a3a273a65387a175a1a471a371
private theorem box27686_28_gram2631_checked : box27686_28_gram2631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2630_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2631_run (by decide +kernel)

private def box27686_28_gram2632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2630_right.bind (run row27686Orientation.signs 32 0x63b8b39898b66375967186217621984086b996b896756175957184719731862176219840974061a5819382738073954391439043847153714031a6219840213084a743a732a761a587a3a273a65387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2632_run0 : Option (Grid 12) := box27686_28_gram2632_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2632_run0_eq : (box27686_28_gram2630_right.bind (run row27686Orientation.signs 32 0x63b8b39898b66375967186217621984086b996b896756175957184719731862176219840974061a5819382738073954391439043847153714031a6219840213084a743a732a761a587a3a273a65387a175a154a182a1a471a371)) = box27686_28_gram2632_run0 := by decide +kernel

private def box27686_28_gram2632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2632_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b66375967186217621984086b996b8967561759571))).map Grid.toRows)
private def box27686_28_gram2632_run32 : Option (Grid 12) := box27686_28_gram2632_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2632_run32_eq : (box27686_28_gram2632_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b66375967186217621984086b996b8967561759571)) = box27686_28_gram2632_run32 := by decide +kernel

private theorem box27686_28_gram2632_run : box27686_28_gram2630_right.bind (run row27686Orientation.signs 45 0x63b8b39898b66375967186217621984086b996b896756175957184719731862176219840974061a5819382738073954391439043847153714031a6219840213084a743a732a761a587a3a273a65387a175a154a182a1a471a371) = box27686_28_gram2632_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b66375967186217621984086b996b896756175957184719731862176219840974061a5819382738073954391439043847153714031a6219840213084a743a732a761a587a3a273a65387a175a154a182a1a471a371 box27686_28_gram2632_run0_eq (box27686_28_gram2632_run32_eq)

def box27686_28_gram2632 : Tree 12 := .close 45 0x63b8b39898b66375967186217621984086b996b896756175957184719731862176219840974061a5819382738073954391439043847153714031a6219840213084a743a732a761a587a3a273a65387a175a154a182a1a471a371
private theorem box27686_28_gram2632_checked : box27686_28_gram2632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2630_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2632_run (by decide +kernel)

def box27686_28_gram2630 : Tree 12 := .split 24 0x819363529571973198a0a940527321738073914363724031327043a732a787a3a07376536372a072a371537170313270 1 10 (135870877542342) box27686_28_gram2631 box27686_28_gram2632
private theorem box27686_28_gram2630_checked : box27686_28_gram2630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2629_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2630_run box27686_28_gram2630_left_eq box27686_28_gram2630_right_eq box27686_28_gram2631_checked box27686_28_gram2632_checked

private def box27686_28_gram2633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2629_right.bind (run row27686Orientation.signs 32 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b861759671862176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270))).map Grid.toRows)
private def box27686_28_gram2633_run0 : Option (Grid 12) := box27686_28_gram2633_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2633_run0_eq : (box27686_28_gram2629_right.bind (run row27686Orientation.signs 32 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b861759671862176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270)) = box27686_28_gram2633_run0 := by decide +kernel

private def box27686_28_gram2633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2633_run0.bind (run row27686Orientation.signs 21 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b8617596718621762161757621))).map Grid.toRows)
private def box27686_28_gram2633_run32 : Option (Grid 12) := box27686_28_gram2633_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2633_run32_eq : (box27686_28_gram2633_run0.bind (run row27686Orientation.signs 21 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b8617596718621762161757621)) = box27686_28_gram2633_run32 := by decide +kernel

private theorem box27686_28_gram2633_run : box27686_28_gram2629_right.bind (run row27686Orientation.signs 53 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b861759671862176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270) = box27686_28_gram2633_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b861759671862176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270 box27686_28_gram2633_run0_eq (box27686_28_gram2633_run32_eq)

def box27686_28_gram2633 : Tree 12 := .close 53 0x2186617575a382a38193a3828261762186b996b898b69671862186b996b861759671862176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270
private theorem box27686_28_gram2633_checked : box27686_28_gram2633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2629_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2633_run (by decide +kernel)

def box27686_28_gram2629 : Tree 12 := .split 3 0x75a1a4717031 3 7 (85645644171039) box27686_28_gram2630 box27686_28_gram2633
private theorem box27686_28_gram2629_checked : box27686_28_gram2629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2621_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2629_run box27686_28_gram2629_left_eq box27686_28_gram2629_right_eq box27686_28_gram2630_checked box27686_28_gram2633_checked

def box27686_28_gram2621 : Tree 12 := .split 1 0x82a1 1 7 (-62104447762052) box27686_28_gram2622 box27686_28_gram2629
theorem box27686_28_gram2621_checked : box27686_28_gram2621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2605_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2621_run box27686_28_gram2621_left_eq box27686_28_gram2621_right_eq box27686_28_gram2622_checked box27686_28_gram2629_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
