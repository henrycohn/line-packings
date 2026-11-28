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
private theorem box27686_28_gram2606_run : box27686_28_gram2605_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2605_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2605_left

private def box27686_28_gram2606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2605_left 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2606_left : Option (Grid 12) := box27686_28_gram2606_leftRows.map Grid.ofRows
private theorem box27686_28_gram2606_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2605_left 0 0 1 7 (-62104447762052) false = box27686_28_gram2606_left := by decide +kernel

private def box27686_28_gram2606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2605_left 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2606_right : Option (Grid 12) := box27686_28_gram2606_rightRows.map Grid.ofRows
private theorem box27686_28_gram2606_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2605_left 0 0 1 7 (-62104447762052) true = box27686_28_gram2606_right := by decide +kernel

private def box27686_28_gram2607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2606_left.bind (run row27686Orientation.signs 12 0x4031984084a743a787a38073507375a1a471a37132717031))).map Grid.toRows)
private def box27686_28_gram2607_run0 : Option (Grid 12) := box27686_28_gram2607_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2607_run0_eq : (box27686_28_gram2606_left.bind (run row27686Orientation.signs 12 0x4031984084a743a787a38073507375a1a471a37132717031)) = box27686_28_gram2607_run0 := by decide +kernel

private theorem box27686_28_gram2607_run : box27686_28_gram2606_left.bind (run row27686Orientation.signs 12 0x4031984084a743a787a38073507375a1a471a37132717031) = box27686_28_gram2607_run0 :=
  box27686_28_gram2607_run0_eq

private def box27686_28_gram2607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2607_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2607_left : Option (Grid 12) := box27686_28_gram2607_leftRows.map Grid.ofRows
private theorem box27686_28_gram2607_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2607_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2607_left := by decide +kernel

private def box27686_28_gram2607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2607_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2607_right : Option (Grid 12) := box27686_28_gram2607_rightRows.map Grid.ofRows
private theorem box27686_28_gram2607_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2607_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2607_right := by decide +kernel

private def box27686_28_gram2608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2607_left.bind (run row27686Orientation.signs 17 0x637298408493819321737653914363723270984043a784938073a371537143717031))).map Grid.toRows)
private def box27686_28_gram2608_run0 : Option (Grid 12) := box27686_28_gram2608_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2608_run0_eq : (box27686_28_gram2607_left.bind (run row27686Orientation.signs 17 0x637298408493819321737653914363723270984043a784938073a371537143717031)) = box27686_28_gram2608_run0 := by decide +kernel

private theorem box27686_28_gram2608_run : box27686_28_gram2607_left.bind (run row27686Orientation.signs 17 0x637298408493819321737653914363723270984043a784938073a371537143717031) = box27686_28_gram2608_run0 :=
  box27686_28_gram2608_run0_eq

private def box27686_28_gram2608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2608_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2608_left : Option (Grid 12) := box27686_28_gram2608_leftRows.map Grid.ofRows
private theorem box27686_28_gram2608_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2608_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2608_left := by decide +kernel

private def box27686_28_gram2608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2608_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2608_right : Option (Grid 12) := box27686_28_gram2608_rightRows.map Grid.ofRows
private theorem box27686_28_gram2608_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2608_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2608_right := by decide +kernel

private def box27686_28_gram2609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2608_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617596719571974186217621984061a581939173a65376536352537184a082a021a091749783a27382735273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2609_run0 : Option (Grid 12) := box27686_28_gram2609_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2609_run0_eq : (box27686_28_gram2608_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617596719571974186217621984061a581939173a65376536352537184a082a021a091749783a27382735273a073807387a175a1a471a371a051)) = box27686_28_gram2609_run0 := by decide +kernel

private def box27686_28_gram2609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2609_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_28_gram2609_run32 : Option (Grid 12) := box27686_28_gram2609_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2609_run32_eq : (box27686_28_gram2609_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_28_gram2609_run32 := by decide +kernel

private theorem box27686_28_gram2609_run : box27686_28_gram2608_left.bind (run row27686Orientation.signs 33 0x862186b996b89675617596719571974186217621984061a581939173a65376536352537184a082a021a091749783a27382735273a073807387a175a1a471a371a051) = box27686_28_gram2609_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862186b996b89675617596719571974186217621984061a581939173a65376536352537184a082a021a091749783a27382735273a073807387a175a1a471a371a051 box27686_28_gram2609_run0_eq (box27686_28_gram2609_run32_eq)

def box27686_28_gram2609 : Tree 12 := .close 33 0x862186b996b89675617596719571974186217621984061a581939173a65376536352537184a082a021a091749783a27382735273a073807387a175a1a471a371a051
private theorem box27686_28_gram2609_checked : box27686_28_gram2609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2608_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2609_run (by decide +kernel)

private def box27686_28_gram2610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2608_right.bind (run row27686Orientation.signs 32 0x862182a021a086b996b89675867561759783827387a185a196719571a05185415031862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2610_run0 : Option (Grid 12) := box27686_28_gram2610_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2610_run0_eq : (box27686_28_gram2608_right.bind (run row27686Orientation.signs 32 0x862182a021a086b996b89675867561759783827387a185a196719571a05185415031862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273a073807387a175a154a1a471a371a051)) = box27686_28_gram2610_run0 := by decide +kernel

private def box27686_28_gram2610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2610_run0.bind (run row27686Orientation.signs 14 0x862182a021a086b996b89675867561759783827387a185a196719571))).map Grid.toRows)
private def box27686_28_gram2610_run32 : Option (Grid 12) := box27686_28_gram2610_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2610_run32_eq : (box27686_28_gram2610_run0.bind (run row27686Orientation.signs 14 0x862182a021a086b996b89675867561759783827387a185a196719571)) = box27686_28_gram2610_run32 := by decide +kernel

private theorem box27686_28_gram2610_run : box27686_28_gram2608_right.bind (run row27686Orientation.signs 46 0x862182a021a086b996b89675867561759783827387a185a196719571a05185415031862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273a073807387a175a154a1a471a371a051) = box27686_28_gram2610_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a021a086b996b89675867561759783827387a185a196719571a05185415031862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273a073807387a175a154a1a471a371a051 box27686_28_gram2610_run0_eq (box27686_28_gram2610_run32_eq)

def box27686_28_gram2610 : Tree 12 := .close 46 0x862182a021a086b996b89675867561759783827387a185a196719571a05185415031862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273a073807387a175a154a1a471a371a051
private theorem box27686_28_gram2610_checked : box27686_28_gram2610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2608_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2610_run (by decide +kernel)

def box27686_28_gram2608 : Tree 12 := .split 17 0x637298408493819321737653914363723270984043a784938073a371537143717031 1 10 (124597981196696) box27686_28_gram2609 box27686_28_gram2610
private theorem box27686_28_gram2608_checked : box27686_28_gram2608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2607_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2608_run box27686_28_gram2608_left_eq box27686_28_gram2608_right_eq box27686_28_gram2609_checked box27686_28_gram2610_checked

private def box27686_28_gram2611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2607_right.bind (run row27686Orientation.signs 22 0x63727653984084a02130849381938073914363723270984043a787a38493a0738073a3716371537132717031))).map Grid.toRows)
private def box27686_28_gram2611_run0 : Option (Grid 12) := box27686_28_gram2611_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2611_run0_eq : (box27686_28_gram2607_right.bind (run row27686Orientation.signs 22 0x63727653984084a02130849381938073914363723270984043a787a38493a0738073a3716371537132717031)) = box27686_28_gram2611_run0 := by decide +kernel

private theorem box27686_28_gram2611_run : box27686_28_gram2607_right.bind (run row27686Orientation.signs 22 0x63727653984084a02130849381938073914363723270984043a787a38493a0738073a3716371537132717031) = box27686_28_gram2611_run0 :=
  box27686_28_gram2611_run0_eq

private def box27686_28_gram2611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2611_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2611_left : Option (Grid 12) := box27686_28_gram2611_leftRows.map Grid.ofRows
private theorem box27686_28_gram2611_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2611_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2611_left := by decide +kernel

private def box27686_28_gram2611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2611_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2611_right : Option (Grid 12) := box27686_28_gram2611_rightRows.map Grid.ofRows
private theorem box27686_28_gram2611_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2611_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2611_right := by decide +kernel

private def box27686_28_gram2612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2611_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a0515031862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2612_run0 : Option (Grid 12) := box27686_28_gram2612_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2612_run0_eq : (box27686_28_gram2611_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a0515031862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a073807387a175a154a1a471a371a051)) = box27686_28_gram2612_run0 := by decide +kernel

private def box27686_28_gram2612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2612_run0.bind (run row27686Orientation.signs 20 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a051503186217621))).map Grid.toRows)
private def box27686_28_gram2612_run32 : Option (Grid 12) := box27686_28_gram2612_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2612_run32_eq : (box27686_28_gram2612_run0.bind (run row27686Orientation.signs 20 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a051503186217621)) = box27686_28_gram2612_run32 := by decide +kernel

private theorem box27686_28_gram2612_run : box27686_28_gram2611_left.bind (run row27686Orientation.signs 52 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a0515031862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a073807387a175a154a1a471a371a051) = box27686_28_gram2612_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a0515031862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a073807387a175a154a1a471a371a051 box27686_28_gram2612_run0_eq (box27686_28_gram2612_run32_eq)

def box27686_28_gram2612 : Tree 12 := .close 52 0x862182a021a086b996b896758675617596a397838573a273827387a185a19571a0515031862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a073807387a175a154a1a471a371a051
private theorem box27686_28_gram2612_checked : box27686_28_gram2612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2611_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2612_run (by decide +kernel)

private def box27686_28_gram2613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2611_right.bind (run row27686Orientation.signs 32 0x862182a021a086b996b896758675617597838273984387a185a19571a051854150318621762184a03270974061a584938193a65376539543914363529571537170515431403121a043a79783a27382735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2613_run0 : Option (Grid 12) := box27686_28_gram2613_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2613_run0_eq : (box27686_28_gram2611_right.bind (run row27686Orientation.signs 32 0x862182a021a086b996b896758675617597838273984387a185a19571a051854150318621762184a03270974061a584938193a65376539543914363529571537170515431403121a043a79783a27382735273a073807387a175a154a1a471a371a051)) = box27686_28_gram2613_run0 := by decide +kernel

private def box27686_28_gram2613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2613_run0.bind (run row27686Orientation.signs 17 0x862182a021a086b996b896758675617597838273984387a185a19571a05185415031))).map Grid.toRows)
private def box27686_28_gram2613_run32 : Option (Grid 12) := box27686_28_gram2613_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2613_run32_eq : (box27686_28_gram2613_run0.bind (run row27686Orientation.signs 17 0x862182a021a086b996b896758675617597838273984387a185a19571a05185415031)) = box27686_28_gram2613_run32 := by decide +kernel

private theorem box27686_28_gram2613_run : box27686_28_gram2611_right.bind (run row27686Orientation.signs 49 0x862182a021a086b996b896758675617597838273984387a185a19571a051854150318621762184a03270974061a584938193a65376539543914363529571537170515431403121a043a79783a27382735273a073807387a175a154a1a471a371a051) = box27686_28_gram2613_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862182a021a086b996b896758675617597838273984387a185a19571a051854150318621762184a03270974061a584938193a65376539543914363529571537170515431403121a043a79783a27382735273a073807387a175a154a1a471a371a051 box27686_28_gram2613_run0_eq (box27686_28_gram2613_run32_eq)

def box27686_28_gram2613 : Tree 12 := .close 49 0x862182a021a086b996b896758675617597838273984387a185a19571a051854150318621762184a03270974061a584938193a65376539543914363529571537170515431403121a043a79783a27382735273a073807387a175a154a1a471a371a051
private theorem box27686_28_gram2613_checked : box27686_28_gram2613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2611_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2613_run (by decide +kernel)

def box27686_28_gram2611 : Tree 12 := .split 22 0x63727653984084a02130849381938073914363723270984043a787a38493a0738073a3716371537132717031 1 10 (124597981196696) box27686_28_gram2612 box27686_28_gram2613
private theorem box27686_28_gram2611_checked : box27686_28_gram2611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2607_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2611_run box27686_28_gram2611_left_eq box27686_28_gram2611_right_eq box27686_28_gram2612_checked box27686_28_gram2613_checked

def box27686_28_gram2607 : Tree 12 := .split 12 0x4031984084a743a787a38073507375a1a471a37132717031 3 7 (85645644171039) box27686_28_gram2608 box27686_28_gram2611
private theorem box27686_28_gram2607_checked : box27686_28_gram2607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2606_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2607_run box27686_28_gram2607_left_eq box27686_28_gram2607_right_eq box27686_28_gram2608_checked box27686_28_gram2611_checked

private def box27686_28_gram2614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2606_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031))).map Grid.toRows)
private def box27686_28_gram2614_run0 : Option (Grid 12) := box27686_28_gram2614_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2614_run0_eq : (box27686_28_gram2606_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031)) = box27686_28_gram2614_run0 := by decide +kernel

private theorem box27686_28_gram2614_run : box27686_28_gram2606_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031) = box27686_28_gram2614_run0 :=
  box27686_28_gram2614_run0_eq

private def box27686_28_gram2614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2614_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2614_left : Option (Grid 12) := box27686_28_gram2614_leftRows.map Grid.ofRows
private theorem box27686_28_gram2614_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2614_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2614_left := by decide +kernel

private def box27686_28_gram2614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2614_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2614_right : Option (Grid 12) := box27686_28_gram2614_rightRows.map Grid.ofRows
private theorem box27686_28_gram2614_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2614_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2614_right := by decide +kernel

private def box27686_28_gram2615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2614_left.bind (run row27686Orientation.signs 19 0x98402173807363728571403132a0327084a743a787a3a07376536372a072a371537170313270))).map Grid.toRows)
private def box27686_28_gram2615_run0 : Option (Grid 12) := box27686_28_gram2615_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2615_run0_eq : (box27686_28_gram2614_left.bind (run row27686Orientation.signs 19 0x98402173807363728571403132a0327084a743a787a3a07376536372a072a371537170313270)) = box27686_28_gram2615_run0 := by decide +kernel

private theorem box27686_28_gram2615_run : box27686_28_gram2614_left.bind (run row27686Orientation.signs 19 0x98402173807363728571403132a0327084a743a787a3a07376536372a072a371537170313270) = box27686_28_gram2615_run0 :=
  box27686_28_gram2615_run0_eq

private def box27686_28_gram2615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2615_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2615_left : Option (Grid 12) := box27686_28_gram2615_leftRows.map Grid.ofRows
private theorem box27686_28_gram2615_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2615_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2615_left := by decide +kernel

private def box27686_28_gram2615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2615_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2615_right : Option (Grid 12) := box27686_28_gram2615_rightRows.map Grid.ofRows
private theorem box27686_28_gram2615_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2615_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2615_right := by decide +kernel

private def box27686_28_gram2616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2615_left.bind (run row27686Orientation.signs 28 0x98b696718621762196b88675617597838273984387a185a184a18621762161a581938273a653765391436352537143a7527375a1a471a371))).map Grid.toRows)
private def box27686_28_gram2616_run0 : Option (Grid 12) := box27686_28_gram2616_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2616_run0_eq : (box27686_28_gram2615_left.bind (run row27686Orientation.signs 28 0x98b696718621762196b88675617597838273984387a185a184a18621762161a581938273a653765391436352537143a7527375a1a471a371)) = box27686_28_gram2616_run0 := by decide +kernel

private theorem box27686_28_gram2616_run : box27686_28_gram2615_left.bind (run row27686Orientation.signs 28 0x98b696718621762196b88675617597838273984387a185a184a18621762161a581938273a653765391436352537143a7527375a1a471a371) = box27686_28_gram2616_run0 :=
  box27686_28_gram2616_run0_eq

def box27686_28_gram2616 : Tree 12 := .close 28 0x98b696718621762196b88675617597838273984387a185a184a18621762161a581938273a653765391436352537143a7527375a1a471a371
private theorem box27686_28_gram2616_checked : box27686_28_gram2616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2615_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2616_run (by decide +kernel)

private def box27686_28_gram2617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2615_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a395718621762121a0a94096b861a598a3978382737653984387a18471a05197415031a6218621a94061a58193a2738273a653914390436352537143a75273a07387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2617_run0 : Option (Grid 12) := box27686_28_gram2617_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2617_run0_eq : (box27686_28_gram2615_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a395718621762121a0a94096b861a598a3978382737653984387a18471a05197415031a6218621a94061a58193a2738273a653914390436352537143a75273a07387a175a182a1a471a371)) = box27686_28_gram2617_run0 := by decide +kernel

private def box27686_28_gram2617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2617_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967598a395718621762121a0a940))).map Grid.toRows)
private def box27686_28_gram2617_run32 : Option (Grid 12) := box27686_28_gram2617_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2617_run32_eq : (box27686_28_gram2617_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967598a395718621762121a0a940)) = box27686_28_gram2617_run32 := by decide +kernel

private theorem box27686_28_gram2617_run : box27686_28_gram2615_right.bind (run row27686Orientation.signs 42 0x86b996b898b6967598a395718621762121a0a94096b861a598a3978382737653984387a18471a05197415031a6218621a94061a58193a2738273a653914390436352537143a75273a07387a175a182a1a471a371) = box27686_28_gram2617_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967598a395718621762121a0a94096b861a598a3978382737653984387a18471a05197415031a6218621a94061a58193a2738273a653914390436352537143a75273a07387a175a182a1a471a371 box27686_28_gram2617_run0_eq (box27686_28_gram2617_run32_eq)

def box27686_28_gram2617 : Tree 12 := .close 42 0x86b996b898b6967598a395718621762121a0a94096b861a598a3978382737653984387a18471a05197415031a6218621a94061a58193a2738273a653914390436352537143a75273a07387a175a182a1a471a371
private theorem box27686_28_gram2617_checked : box27686_28_gram2617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2615_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2617_run (by decide +kernel)

def box27686_28_gram2615 : Tree 12 := .split 19 0x98402173807363728571403132a0327084a743a787a3a07376536372a072a371537170313270 1 10 (124597981196696) box27686_28_gram2616 box27686_28_gram2617
private theorem box27686_28_gram2615_checked : box27686_28_gram2615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2614_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2615_run box27686_28_gram2615_left_eq box27686_28_gram2615_right_eq box27686_28_gram2616_checked box27686_28_gram2617_checked

private def box27686_28_gram2618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2614_right.bind (run row27686Orientation.signs 14 0x6372765363724031327084a743a732a787a32173a371537170313270))).map Grid.toRows)
private def box27686_28_gram2618_run0 : Option (Grid 12) := box27686_28_gram2618_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2618_run0_eq : (box27686_28_gram2614_right.bind (run row27686Orientation.signs 14 0x6372765363724031327084a743a732a787a32173a371537170313270)) = box27686_28_gram2618_run0 := by decide +kernel

private theorem box27686_28_gram2618_run : box27686_28_gram2614_right.bind (run row27686Orientation.signs 14 0x6372765363724031327084a743a732a787a32173a371537170313270) = box27686_28_gram2618_run0 :=
  box27686_28_gram2618_run0_eq

private def box27686_28_gram2618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2618_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2618_left : Option (Grid 12) := box27686_28_gram2618_leftRows.map Grid.ofRows
private theorem box27686_28_gram2618_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2618_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2618_left := by decide +kernel

private def box27686_28_gram2618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2618_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2618_right : Option (Grid 12) := box27686_28_gram2618_rightRows.map Grid.ofRows
private theorem box27686_28_gram2618_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2618_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2618_right := by decide +kernel

private def box27686_28_gram2619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2618_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175984360728621762184a082a021a061a597838073a6537653635287a185a19571a05197419541854150318193a2735273914363725371403184a032a0984043a7a0738073765375a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2619_run0 : Option (Grid 12) := box27686_28_gram2619_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2619_run0_eq : (box27686_28_gram2618_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175984360728621762184a082a021a061a597838073a6537653635287a185a19571a05197419541854150318193a2735273914363725371403184a032a0984043a7a0738073765375a154a1a471a371a051)) = box27686_28_gram2619_run0 := by decide +kernel

private def box27686_28_gram2619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2619_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b8967586756175984360728621762184a082a021a061a5))).map Grid.toRows)
private def box27686_28_gram2619_run32 : Option (Grid 12) := box27686_28_gram2619_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2619_run32_eq : (box27686_28_gram2619_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b8967586756175984360728621762184a082a021a061a5)) = box27686_28_gram2619_run32 := by decide +kernel

private theorem box27686_28_gram2619_run : box27686_28_gram2618_left.bind (run row27686Orientation.signs 48 0x70627681608186b996b8967586756175984360728621762184a082a021a061a597838073a6537653635287a185a19571a05197419541854150318193a2735273914363725371403184a032a0984043a7a0738073765375a154a1a471a371a051) = box27686_28_gram2619_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x70627681608186b996b8967586756175984360728621762184a082a021a061a597838073a6537653635287a185a19571a05197419541854150318193a2735273914363725371403184a032a0984043a7a0738073765375a154a1a471a371a051 box27686_28_gram2619_run0_eq (box27686_28_gram2619_run32_eq)

def box27686_28_gram2619 : Tree 12 := .close 48 0x70627681608186b996b8967586756175984360728621762184a082a021a061a597838073a6537653635287a185a19571a05197419541854150318193a2735273914363725371403184a032a0984043a7a0738073765375a154a1a471a371a051
private theorem box27686_28_gram2619_checked : box27686_28_gram2619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2618_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2619_run (by decide +kernel)

private def box27686_28_gram2620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2618_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571a05197415031a621862121a061a598a38193a2738273a65376539843914390436352537184a0a940984043a732a787a35273a073807375a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2620_run0 : Option (Grid 12) := box27686_28_gram2620_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2620_run0_eq : (box27686_28_gram2618_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571a05197415031a621862121a061a598a38193a2738273a65376539843914390436352537184a0a940984043a732a787a35273a073807375a182a1a471a371a051)) = box27686_28_gram2620_run0 := by decide +kernel

private def box27686_28_gram2620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2620_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571))).map Grid.toRows)
private def box27686_28_gram2620_run32 : Option (Grid 12) := box27686_28_gram2620_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2620_run32_eq : (box27686_28_gram2620_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571)) = box27686_28_gram2620_run32 := by decide +kernel

private theorem box27686_28_gram2620_run : box27686_28_gram2618_right.bind (run row27686Orientation.signs 49 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571a05197415031a621862121a061a598a38193a2738273a65376539843914390436352537184a0a940984043a732a787a35273a073807375a182a1a471a371a051) = box27686_28_gram2620_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571a05197415031a621862121a061a598a38193a2738273a65376539843914390436352537184a0a940984043a732a787a35273a073807375a182a1a471a371a051 box27686_28_gram2620_run0_eq (box27686_28_gram2620_run32_eq)

def box27686_28_gram2620 : Tree 12 := .close 49 0x862186b996b898b69675617598a38621762121a0a94096b861a59783827387a19571a05197415031a621862121a061a598a38193a2738273a65376539843914390436352537184a0a940984043a732a787a35273a073807375a182a1a471a371a051
private theorem box27686_28_gram2620_checked : box27686_28_gram2620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2618_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2620_run (by decide +kernel)

def box27686_28_gram2618 : Tree 12 := .split 14 0x6372765363724031327084a743a732a787a32173a371537170313270 1 10 (124597981196696) box27686_28_gram2619 box27686_28_gram2620
private theorem box27686_28_gram2618_checked : box27686_28_gram2618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2614_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2618_run box27686_28_gram2618_left_eq box27686_28_gram2618_right_eq box27686_28_gram2619_checked box27686_28_gram2620_checked

def box27686_28_gram2614 : Tree 12 := .split 4 0x507375a1a4717031 3 7 (85645644171039) box27686_28_gram2615 box27686_28_gram2618
private theorem box27686_28_gram2614_checked : box27686_28_gram2614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2606_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2614_run box27686_28_gram2614_left_eq box27686_28_gram2614_right_eq box27686_28_gram2615_checked box27686_28_gram2618_checked

def box27686_28_gram2606 : Tree 12 := .split 0 0x0 1 7 (-62104447762052) box27686_28_gram2607 box27686_28_gram2614
theorem box27686_28_gram2606_checked : box27686_28_gram2606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2605_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2606_run box27686_28_gram2606_left_eq box27686_28_gram2606_right_eq box27686_28_gram2607_checked box27686_28_gram2614_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
