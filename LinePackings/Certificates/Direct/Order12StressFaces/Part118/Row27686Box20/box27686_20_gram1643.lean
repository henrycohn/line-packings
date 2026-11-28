module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1642_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031))).map Grid.toRows)
private def box27686_20_gram1643_run0 : Option (Grid 12) := box27686_20_gram1643_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1643_run0_eq : (box27686_20_gram1642_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031)) = box27686_20_gram1643_run0 := by decide +kernel

private theorem box27686_20_gram1643_run : box27686_20_gram1642_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031) = box27686_20_gram1643_run0 :=
  box27686_20_gram1643_run0_eq

private def box27686_20_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1643_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1643_left : Option (Grid 12) := box27686_20_gram1643_leftRows.map Grid.ofRows
private theorem box27686_20_gram1643_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1643_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1643_left := by decide +kernel

private def box27686_20_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1643_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1643_right : Option (Grid 12) := box27686_20_gram1643_rightRows.map Grid.ofRows
private theorem box27686_20_gram1643_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1643_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1643_right := by decide +kernel

private def box27686_20_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1643_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031))).map Grid.toRows)
private def box27686_20_gram1644_run0 : Option (Grid 12) := box27686_20_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1644_run0_eq : (box27686_20_gram1643_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031)) = box27686_20_gram1644_run0 := by decide +kernel

private theorem box27686_20_gram1644_run : box27686_20_gram1643_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031) = box27686_20_gram1644_run0 :=
  box27686_20_gram1644_run0_eq

private def box27686_20_gram1644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1644_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1644_left : Option (Grid 12) := box27686_20_gram1644_leftRows.map Grid.ofRows
private theorem box27686_20_gram1644_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1644_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1644_left := by decide +kernel

private def box27686_20_gram1644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1644_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1644_right : Option (Grid 12) := box27686_20_gram1644_rightRows.map Grid.ofRows
private theorem box27686_20_gram1644_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1644_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1644_right := by decide +kernel

private def box27686_20_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1644_left.bind (run row27686Orientation.signs 20 0x76532130637287a1327081937653914363725371705198a0a94087a380a375a154a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram1645_run0 : Option (Grid 12) := box27686_20_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1645_run0_eq : (box27686_20_gram1644_left.bind (run row27686Orientation.signs 20 0x76532130637287a1327081937653914363725371705198a0a94087a380a375a154a1a471a371a051)) = box27686_20_gram1645_run0 := by decide +kernel

private theorem box27686_20_gram1645_run : box27686_20_gram1644_left.bind (run row27686Orientation.signs 20 0x76532130637287a1327081937653914363725371705198a0a94087a380a375a154a1a471a371a051) = box27686_20_gram1645_run0 :=
  box27686_20_gram1645_run0_eq

private def box27686_20_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1645_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1645_left : Option (Grid 12) := box27686_20_gram1645_leftRows.map Grid.ofRows
private theorem box27686_20_gram1645_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1645_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1645_left := by decide +kernel

private def box27686_20_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1645_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1645_right : Option (Grid 12) := box27686_20_gram1645_rightRows.map Grid.ofRows
private theorem box27686_20_gram1645_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1645_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1645_right := by decide +kernel

private def box27686_20_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1645_left.bind (run row27686Orientation.signs 32 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0a980a940984091748493819397838573a2738273527380739143615287a15031403184a0327043a7849381935273a073807391436072a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1646_run0 : Option (Grid 12) := box27686_20_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1646_run0_eq : (box27686_20_gram1645_left.bind (run row27686Orientation.signs 32 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0a980a940984091748493819397838573a2738273527380739143615287a15031403184a0327043a7849381935273a073807391436072a3715371437170313270)) = box27686_20_gram1646_run0 := by decide +kernel

private def box27686_20_gram1646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1646_run0.bind (run row27686Orientation.signs 32 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0))).map Grid.toRows)
private def box27686_20_gram1646_run32 : Option (Grid 12) := box27686_20_gram1646_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1646_run32_eq : (box27686_20_gram1646_run0.bind (run row27686Orientation.signs 32 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0)) = box27686_20_gram1646_run32 := by decide +kernel

private def box27686_20_gram1646_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1646_run32.bind (run row27686Orientation.signs 32 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183))).map Grid.toRows)
private def box27686_20_gram1646_run64 : Option (Grid 12) := box27686_20_gram1646_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1646_run64_eq : (box27686_20_gram1646_run32.bind (run row27686Orientation.signs 32 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183)) = box27686_20_gram1646_run64 := by decide +kernel

private def box27686_20_gram1646_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1646_run64.bind (run row27686Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27686_20_gram1646_run96 : Option (Grid 12) := box27686_20_gram1646_run96Rows.map Grid.ofRows
private theorem box27686_20_gram1646_run96_eq : (box27686_20_gram1646_run64.bind (run row27686Orientation.signs 1 0xb065)) = box27686_20_gram1646_run96 := by decide +kernel

private theorem box27686_20_gram1646_run : box27686_20_gram1645_left.bind (run row27686Orientation.signs 97 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0a980a940984091748493819397838573a2738273527380739143615287a15031403184a0327043a7849381935273a073807391436072a3715371437170313270) = box27686_20_gram1646_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0a980a940984091748493819397838573a2738273527380739143615287a15031403184a0327043a7849381935273a073807391436072a3715371437170313270 box27686_20_gram1646_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0 box27686_20_gram1646_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183 box27686_20_gram1646_run64_eq (box27686_20_gram1646_run96_eq)))

def box27686_20_gram1646 : Tree 12 := .close 97 0xb065b094b5846073b453b562b0626352763285a14391b481b2814081b5715431903184902180637063b960a996b8b398b19884a782a7a685b184917481939783b183857382739173817380737692967287a185a1b781974187319031862184a092a08490984096b8b39891748193978391738073615287a19031862184a082a021a0a980a940984091748493819397838573a2738273527380739143615287a15031403184a0327043a7849381935273a073807391436072a3715371437170313270
private theorem box27686_20_gram1646_checked : box27686_20_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1645_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1646_run (by decide +kernel)

private def box27686_20_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1645_right.bind (run row27686Orientation.signs 32 0x86b996b8967586759783857387a1957187418621762184a098409740213061a58493819382738073a653765395439143635287a19571403184a0327043a7849381935273a0738073975391436372a37153714371327175317031))).map Grid.toRows)
private def box27686_20_gram1647_run0 : Option (Grid 12) := box27686_20_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1647_run0_eq : (box27686_20_gram1645_right.bind (run row27686Orientation.signs 32 0x86b996b8967586759783857387a1957187418621762184a098409740213061a58493819382738073a653765395439143635287a19571403184a0327043a7849381935273a0738073975391436372a37153714371327175317031)) = box27686_20_gram1647_run0 := by decide +kernel

private def box27686_20_gram1647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1647_run0.bind (run row27686Orientation.signs 13 0x86b996b8967586759783857387a1957187418621762184a09840))).map Grid.toRows)
private def box27686_20_gram1647_run32 : Option (Grid 12) := box27686_20_gram1647_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1647_run32_eq : (box27686_20_gram1647_run0.bind (run row27686Orientation.signs 13 0x86b996b8967586759783857387a1957187418621762184a09840)) = box27686_20_gram1647_run32 := by decide +kernel

private theorem box27686_20_gram1647_run : box27686_20_gram1645_right.bind (run row27686Orientation.signs 45 0x86b996b8967586759783857387a1957187418621762184a098409740213061a58493819382738073a653765395439143635287a19571403184a0327043a7849381935273a0738073975391436372a37153714371327175317031) = box27686_20_gram1647_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b8967586759783857387a1957187418621762184a098409740213061a58493819382738073a653765395439143635287a19571403184a0327043a7849381935273a0738073975391436372a37153714371327175317031 box27686_20_gram1647_run0_eq (box27686_20_gram1647_run32_eq)

def box27686_20_gram1647 : Tree 12 := .close 45 0x86b996b8967586759783857387a1957187418621762184a098409740213061a58493819382738073a653765395439143635287a19571403184a0327043a7849381935273a0738073975391436372a37153714371327175317031
private theorem box27686_20_gram1647_checked : box27686_20_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1645_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1647_run (by decide +kernel)

def box27686_20_gram1645 : Tree 12 := .split 20 0x76532130637287a1327081937653914363725371705198a0a94087a380a375a154a1a471a371a051 3 7 (94807086472966) box27686_20_gram1646 box27686_20_gram1647
private theorem box27686_20_gram1645_checked : box27686_20_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1644_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1645_run box27686_20_gram1645_left_eq box27686_20_gram1645_right_eq box27686_20_gram1646_checked box27686_20_gram1647_checked

private def box27686_20_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1644_right.bind (run row27686Orientation.signs 17 0x7653637287a376536372a05198a03270a9408073547153717051a07375a1a471a371))).map Grid.toRows)
private def box27686_20_gram1648_run0 : Option (Grid 12) := box27686_20_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1648_run0_eq : (box27686_20_gram1644_right.bind (run row27686Orientation.signs 17 0x7653637287a376536372a05198a03270a9408073547153717051a07375a1a471a371)) = box27686_20_gram1648_run0 := by decide +kernel

private theorem box27686_20_gram1648_run : box27686_20_gram1644_right.bind (run row27686Orientation.signs 17 0x7653637287a376536372a05198a03270a9408073547153717051a07375a1a471a371) = box27686_20_gram1648_run0 :=
  box27686_20_gram1648_run0_eq

private def box27686_20_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1648_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1648_left : Option (Grid 12) := box27686_20_gram1648_leftRows.map Grid.ofRows
private theorem box27686_20_gram1648_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1648_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1648_left := by decide +kernel

private def box27686_20_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1648_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1648_right : Option (Grid 12) := box27686_20_gram1648_rightRows.map Grid.ofRows
private theorem box27686_20_gram1648_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1648_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1648_right := by decide +kernel

private def box27686_20_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1648_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561758273984387a18621762184a082a09740213061a584938193a2738073a65376539543914363529571974154314031327043a732a787a35273a07391436372a371537170313270))).map Grid.toRows)
private def box27686_20_gram1649_run0 : Option (Grid 12) := box27686_20_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1649_run0_eq : (box27686_20_gram1648_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561758273984387a18621762184a082a09740213061a584938193a2738073a65376539543914363529571974154314031327043a732a787a35273a07391436372a371537170313270)) = box27686_20_gram1649_run0 := by decide +kernel

private def box27686_20_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1649_run0.bind (run row27686Orientation.signs 8 0x862186b996b8967561758273984387a1))).map Grid.toRows)
private def box27686_20_gram1649_run32 : Option (Grid 12) := box27686_20_gram1649_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1649_run32_eq : (box27686_20_gram1649_run0.bind (run row27686Orientation.signs 8 0x862186b996b8967561758273984387a1)) = box27686_20_gram1649_run32 := by decide +kernel

private theorem box27686_20_gram1649_run : box27686_20_gram1648_left.bind (run row27686Orientation.signs 40 0x862186b996b8967561758273984387a18621762184a082a09740213061a584938193a2738073a65376539543914363529571974154314031327043a732a787a35273a07391436372a371537170313270) = box27686_20_gram1649_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b996b8967561758273984387a18621762184a082a09740213061a584938193a2738073a65376539543914363529571974154314031327043a732a787a35273a07391436372a371537170313270 box27686_20_gram1649_run0_eq (box27686_20_gram1649_run32_eq)

def box27686_20_gram1649 : Tree 12 := .close 40 0x862186b996b8967561758273984387a18621762184a082a09740213061a584938193a2738073a65376539543914363529571974154314031327043a732a787a35273a07391436372a371537170313270
private theorem box27686_20_gram1649_checked : box27686_20_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1648_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1649_run (by decide +kernel)

private def box27686_20_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1648_right.bind (run row27686Orientation.signs 32 0x98b6967597549843954395718621762184a082a09740213086b943a761a596a38193a273a6539843914380436352a451a351543184a03270a94043a732a7a67584935273a07380739753a371637153713271705175317031))).map Grid.toRows)
private def box27686_20_gram1650_run0 : Option (Grid 12) := box27686_20_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1650_run0_eq : (box27686_20_gram1648_right.bind (run row27686Orientation.signs 32 0x98b6967597549843954395718621762184a082a09740213086b943a761a596a38193a273a6539843914380436352a451a351543184a03270a94043a732a7a67584935273a07380739753a371637153713271705175317031)) = box27686_20_gram1650_run0 := by decide +kernel

private def box27686_20_gram1650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1650_run0.bind (run row27686Orientation.signs 12 0x98b6967597549843954395718621762184a082a097402130))).map Grid.toRows)
private def box27686_20_gram1650_run32 : Option (Grid 12) := box27686_20_gram1650_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1650_run32_eq : (box27686_20_gram1650_run0.bind (run row27686Orientation.signs 12 0x98b6967597549843954395718621762184a082a097402130)) = box27686_20_gram1650_run32 := by decide +kernel

private theorem box27686_20_gram1650_run : box27686_20_gram1648_right.bind (run row27686Orientation.signs 44 0x98b6967597549843954395718621762184a082a09740213086b943a761a596a38193a273a6539843914380436352a451a351543184a03270a94043a732a7a67584935273a07380739753a371637153713271705175317031) = box27686_20_gram1650_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967597549843954395718621762184a082a09740213086b943a761a596a38193a273a6539843914380436352a451a351543184a03270a94043a732a7a67584935273a07380739753a371637153713271705175317031 box27686_20_gram1650_run0_eq (box27686_20_gram1650_run32_eq)

def box27686_20_gram1650 : Tree 12 := .close 44 0x98b6967597549843954395718621762184a082a09740213086b943a761a596a38193a273a6539843914380436352a451a351543184a03270a94043a732a7a67584935273a07380739753a371637153713271705175317031
private theorem box27686_20_gram1650_checked : box27686_20_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1648_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1650_run (by decide +kernel)

def box27686_20_gram1648 : Tree 12 := .split 17 0x7653637287a376536372a05198a03270a9408073547153717051a07375a1a471a371 3 7 (94807086472966) box27686_20_gram1649 box27686_20_gram1650
private theorem box27686_20_gram1648_checked : box27686_20_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1644_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1648_run box27686_20_gram1648_left_eq box27686_20_gram1648_right_eq box27686_20_gram1649_checked box27686_20_gram1650_checked

def box27686_20_gram1644 : Tree 12 := .split 7 0x5031403153714371327175317031 1 10 (127490167093844) box27686_20_gram1645 box27686_20_gram1648
private theorem box27686_20_gram1644_checked : box27686_20_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1643_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1644_run box27686_20_gram1644_left_eq box27686_20_gram1644_right_eq box27686_20_gram1645_checked box27686_20_gram1648_checked

private def box27686_20_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1643_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_20_gram1651_run0 : Option (Grid 12) := box27686_20_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1651_run0_eq : (box27686_20_gram1643_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_20_gram1651_run0 := by decide +kernel

private theorem box27686_20_gram1651_run : box27686_20_gram1643_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_20_gram1651_run0 :=
  box27686_20_gram1651_run0_eq

private def box27686_20_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1651_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1651_left : Option (Grid 12) := box27686_20_gram1651_leftRows.map Grid.ofRows
private theorem box27686_20_gram1651_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1651_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1651_left := by decide +kernel

private def box27686_20_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1651_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1651_right : Option (Grid 12) := box27686_20_gram1651_rightRows.map Grid.ofRows
private theorem box27686_20_gram1651_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1651_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1651_right := by decide +kernel

private def box27686_20_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1651_left.bind (run row27686Orientation.signs 12 0x98a0a940a9838073984084a787a380a3a07375a1a471a371))).map Grid.toRows)
private def box27686_20_gram1652_run0 : Option (Grid 12) := box27686_20_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1652_run0_eq : (box27686_20_gram1651_left.bind (run row27686Orientation.signs 12 0x98a0a940a9838073984084a787a380a3a07375a1a471a371)) = box27686_20_gram1652_run0 := by decide +kernel

private theorem box27686_20_gram1652_run : box27686_20_gram1651_left.bind (run row27686Orientation.signs 12 0x98a0a940a9838073984084a787a380a3a07375a1a471a371) = box27686_20_gram1652_run0 :=
  box27686_20_gram1652_run0_eq

private def box27686_20_gram1652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1652_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1652_left : Option (Grid 12) := box27686_20_gram1652_leftRows.map Grid.ofRows
private theorem box27686_20_gram1652_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1652_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1652_left := by decide +kernel

private def box27686_20_gram1652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1652_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1652_right : Option (Grid 12) := box27686_20_gram1652_rightRows.map Grid.ofRows
private theorem box27686_20_gram1652_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1652_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1652_right := by decide +kernel

private def box27686_20_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1652_left.bind (run row27686Orientation.signs 26 0x63727692978387a192a0a9408193a2735273984391439043403184a0327043a732a78493a983a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1653_run0 : Option (Grid 12) := box27686_20_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1653_run0_eq : (box27686_20_gram1652_left.bind (run row27686Orientation.signs 26 0x63727692978387a192a0a9408193a2735273984391439043403184a0327043a732a78493a983a0738073a072a371537143717031)) = box27686_20_gram1653_run0 := by decide +kernel

private theorem box27686_20_gram1653_run : box27686_20_gram1652_left.bind (run row27686Orientation.signs 26 0x63727692978387a192a0a9408193a2735273984391439043403184a0327043a732a78493a983a0738073a072a371537143717031) = box27686_20_gram1653_run0 :=
  box27686_20_gram1653_run0_eq

private def box27686_20_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1653_run0 0 0 1 7 (-53040287816916) false).map Grid.toRows)
private def box27686_20_gram1653_left : Option (Grid 12) := box27686_20_gram1653_leftRows.map Grid.ofRows
private theorem box27686_20_gram1653_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1653_run0 0 0 1 7 (-53040287816916) false = box27686_20_gram1653_left := by decide +kernel

private def box27686_20_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1653_run0 0 0 1 7 (-53040287816916) true).map Grid.toRows)
private def box27686_20_gram1653_right : Option (Grid 12) := box27686_20_gram1653_rightRows.map Grid.ofRows
private theorem box27686_20_gram1653_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1653_run0 0 0 1 7 (-53040287816916) true = box27686_20_gram1653_right := by decide +kernel

private def box27686_20_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1653_left.bind (run row27686Orientation.signs 27 0x98b6967586758573984385718621762184a082a061a52173a0738073a6539543635287a175a19571a4715471a3715371437132719741))).map Grid.toRows)
private def box27686_20_gram1654_run0 : Option (Grid 12) := box27686_20_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1654_run0_eq : (box27686_20_gram1653_left.bind (run row27686Orientation.signs 27 0x98b6967586758573984385718621762184a082a061a52173a0738073a6539543635287a175a19571a4715471a3715371437132719741)) = box27686_20_gram1654_run0 := by decide +kernel

private theorem box27686_20_gram1654_run : box27686_20_gram1653_left.bind (run row27686Orientation.signs 27 0x98b6967586758573984385718621762184a082a061a52173a0738073a6539543635287a175a19571a4715471a3715371437132719741) = box27686_20_gram1654_run0 :=
  box27686_20_gram1654_run0_eq

def box27686_20_gram1654 : Tree 12 := .close 27 0x98b6967586758573984385718621762184a082a061a52173a0738073a6539543635287a175a19571a4715471a3715371437132719741
private theorem box27686_20_gram1654_checked : box27686_20_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1653_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1654_run (by decide +kernel)

private def box27686_20_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1653_right.bind (run row27686Orientation.signs 32 0x826186b996b86175867382739843769296726352615287a15371973184a092a021a03270213043a78193a983a2735273a073807391439043a07275a1a471a371637143717031))).map Grid.toRows)
private def box27686_20_gram1655_run0 : Option (Grid 12) := box27686_20_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1655_run0_eq : (box27686_20_gram1653_right.bind (run row27686Orientation.signs 32 0x826186b996b86175867382739843769296726352615287a15371973184a092a021a03270213043a78193a983a2735273a073807391439043a07275a1a471a371637143717031)) = box27686_20_gram1655_run0 := by decide +kernel

private def box27686_20_gram1655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1655_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_20_gram1655_run32 : Option (Grid 12) := box27686_20_gram1655_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1655_run32_eq : (box27686_20_gram1655_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_20_gram1655_run32 := by decide +kernel

private theorem box27686_20_gram1655_run : box27686_20_gram1653_right.bind (run row27686Orientation.signs 35 0x826186b996b86175867382739843769296726352615287a15371973184a092a021a03270213043a78193a983a2735273a073807391439043a07275a1a471a371637143717031) = box27686_20_gram1655_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b86175867382739843769296726352615287a15371973184a092a021a03270213043a78193a983a2735273a073807391439043a07275a1a471a371637143717031 box27686_20_gram1655_run0_eq (box27686_20_gram1655_run32_eq)

def box27686_20_gram1655 : Tree 12 := .close 35 0x826186b996b86175867382739843769296726352615287a15371973184a092a021a03270213043a78193a983a2735273a073807391439043a07275a1a471a371637143717031
private theorem box27686_20_gram1655_checked : box27686_20_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1653_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1655_run (by decide +kernel)

def box27686_20_gram1653 : Tree 12 := .split 26 0x63727692978387a192a0a9408193a2735273984391439043403184a0327043a732a78493a983a0738073a072a371537143717031 1 7 (-53040287816916) box27686_20_gram1654 box27686_20_gram1655
private theorem box27686_20_gram1653_checked : box27686_20_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1652_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1653_run box27686_20_gram1653_left_eq box27686_20_gram1653_right_eq box27686_20_gram1654_checked box27686_20_gram1655_checked

private def box27686_20_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1652_right.bind (run row27686Orientation.signs 22 0x6372765363729783615287a121308193527398439143403184a0327043a732a78493a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1656_run0 : Option (Grid 12) := box27686_20_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1656_run0_eq : (box27686_20_gram1652_right.bind (run row27686Orientation.signs 22 0x6372765363729783615287a121308193527398439143403184a0327043a732a78493a072a371537143717031)) = box27686_20_gram1656_run0 := by decide +kernel

private theorem box27686_20_gram1656_run : box27686_20_gram1652_right.bind (run row27686Orientation.signs 22 0x6372765363729783615287a121308193527398439143403184a0327043a732a78493a072a371537143717031) = box27686_20_gram1656_run0 :=
  box27686_20_gram1656_run0_eq

private def box27686_20_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1656_run0 0 0 1 7 (-53040287816916) false).map Grid.toRows)
private def box27686_20_gram1656_left : Option (Grid 12) := box27686_20_gram1656_leftRows.map Grid.ofRows
private theorem box27686_20_gram1656_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1656_run0 0 0 1 7 (-53040287816916) false = box27686_20_gram1656_left := by decide +kernel

private def box27686_20_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1656_run0 0 0 1 7 (-53040287816916) true).map Grid.toRows)
private def box27686_20_gram1656_right : Option (Grid 12) := box27686_20_gram1656_rightRows.map Grid.ofRows
private theorem box27686_20_gram1656_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1656_run0 0 0 1 7 (-53040287816916) true = box27686_20_gram1656_right := by decide +kernel

private def box27686_20_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1656_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a586738273a6539843954376929672635287a195715471537184a092a03270a94043a732a78193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031))).map Grid.toRows)
private def box27686_20_gram1657_run0 : Option (Grid 12) := box27686_20_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1657_run0_eq : (box27686_20_gram1656_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a586738273a6539843954376929672635287a195715471537184a092a03270a94043a732a78193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031)) = box27686_20_gram1657_run0 := by decide +kernel

private def box27686_20_gram1657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1657_run0.bind (run row27686Orientation.signs 11 0x826186b996b896a561a586738273a653984395437692))).map Grid.toRows)
private def box27686_20_gram1657_run32 : Option (Grid 12) := box27686_20_gram1657_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1657_run32_eq : (box27686_20_gram1657_run0.bind (run row27686Orientation.signs 11 0x826186b996b896a561a586738273a653984395437692)) = box27686_20_gram1657_run32 := by decide +kernel

private theorem box27686_20_gram1657_run : box27686_20_gram1656_left.bind (run row27686Orientation.signs 43 0x826186b996b896a561a586738273a6539843954376929672635287a195715471537184a092a03270a94043a732a78193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031) = box27686_20_gram1657_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b896a561a586738273a6539843954376929672635287a195715471537184a092a03270a94043a732a78193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031 box27686_20_gram1657_run0_eq (box27686_20_gram1657_run32_eq)

def box27686_20_gram1657 : Tree 12 := .close 43 0x826186b996b896a561a586738273a6539843954376929672635287a195715471537184a092a03270a94043a732a78193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031
private theorem box27686_20_gram1657_checked : box27686_20_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1656_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1657_run (by decide +kernel)

private def box27686_20_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1656_right.bind (run row27686Orientation.signs 32 0x846282616431648086b996b8617584938273617380739843769296726472635287a197314031862184a092a082a042a03270a940213043a742a732a78193a983a2735273a0738073765391439043a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1658_run0 : Option (Grid 12) := box27686_20_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1658_run0_eq : (box27686_20_gram1656_right.bind (run row27686Orientation.signs 32 0x846282616431648086b996b8617584938273617380739843769296726472635287a197314031862184a092a082a042a03270a940213043a742a732a78193a983a2735273a0738073765391439043a072607275a1a471a37143717031)) = box27686_20_gram1658_run0 := by decide +kernel

private def box27686_20_gram1658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1658_run0.bind (run row27686Orientation.signs 14 0x846282616431648086b996b861758493827361738073984376929672))).map Grid.toRows)
private def box27686_20_gram1658_run32 : Option (Grid 12) := box27686_20_gram1658_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1658_run32_eq : (box27686_20_gram1658_run0.bind (run row27686Orientation.signs 14 0x846282616431648086b996b861758493827361738073984376929672)) = box27686_20_gram1658_run32 := by decide +kernel

private theorem box27686_20_gram1658_run : box27686_20_gram1656_right.bind (run row27686Orientation.signs 46 0x846282616431648086b996b8617584938273617380739843769296726472635287a197314031862184a092a082a042a03270a940213043a742a732a78193a983a2735273a0738073765391439043a072607275a1a471a37143717031) = box27686_20_gram1658_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x846282616431648086b996b8617584938273617380739843769296726472635287a197314031862184a092a082a042a03270a940213043a742a732a78193a983a2735273a0738073765391439043a072607275a1a471a37143717031 box27686_20_gram1658_run0_eq (box27686_20_gram1658_run32_eq)

def box27686_20_gram1658 : Tree 12 := .close 46 0x846282616431648086b996b8617584938273617380739843769296726472635287a197314031862184a092a082a042a03270a940213043a742a732a78193a983a2735273a0738073765391439043a072607275a1a471a37143717031
private theorem box27686_20_gram1658_checked : box27686_20_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1656_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1658_run (by decide +kernel)

def box27686_20_gram1656 : Tree 12 := .split 22 0x6372765363729783615287a121308193527398439143403184a0327043a732a78493a072a371537143717031 1 7 (-53040287816916) box27686_20_gram1657 box27686_20_gram1658
private theorem box27686_20_gram1656_checked : box27686_20_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1652_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1656_run box27686_20_gram1656_left_eq box27686_20_gram1656_right_eq box27686_20_gram1657_checked box27686_20_gram1658_checked

def box27686_20_gram1652 : Tree 12 := .split 12 0x98a0a940a9838073984084a787a380a3a07375a1a471a371 3 7 (94807086472966) box27686_20_gram1653 box27686_20_gram1656
private theorem box27686_20_gram1652_checked : box27686_20_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1651_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1652_run box27686_20_gram1652_left_eq box27686_20_gram1652_right_eq box27686_20_gram1653_checked box27686_20_gram1656_checked

private def box27686_20_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1651_right.bind (run row27686Orientation.signs 16 0x7653637276536372765363725371403143a732a787a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1659_run0 : Option (Grid 12) := box27686_20_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1659_run0_eq : (box27686_20_gram1651_right.bind (run row27686Orientation.signs 16 0x7653637276536372765363725371403143a732a787a3a07375a154a1a471a371)) = box27686_20_gram1659_run0 := by decide +kernel

private theorem box27686_20_gram1659_run : box27686_20_gram1651_right.bind (run row27686Orientation.signs 16 0x7653637276536372765363725371403143a732a787a3a07375a154a1a471a371) = box27686_20_gram1659_run0 :=
  box27686_20_gram1659_run0_eq

private def box27686_20_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1659_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1659_left : Option (Grid 12) := box27686_20_gram1659_leftRows.map Grid.ofRows
private theorem box27686_20_gram1659_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1659_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1659_left := by decide +kernel

private def box27686_20_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1659_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1659_right : Option (Grid 12) := box27686_20_gram1659_rightRows.map Grid.ofRows
private theorem box27686_20_gram1659_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1659_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1659_right := by decide +kernel

private def box27686_20_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1659_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586217621984061a595719731a62184a09740213084938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a371537170313270))).map Grid.toRows)
private def box27686_20_gram1660_run0 : Option (Grid 12) := box27686_20_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1660_run0_eq : (box27686_20_gram1659_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586217621984061a595719731a62184a09740213084938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a371537170313270)) = box27686_20_gram1660_run0 := by decide +kernel

private def box27686_20_gram1660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1660_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967586217621984061a595719731))).map Grid.toRows)
private def box27686_20_gram1660_run32 : Option (Grid 12) := box27686_20_gram1660_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1660_run32_eq : (box27686_20_gram1660_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967586217621984061a595719731)) = box27686_20_gram1660_run32 := by decide +kernel

private theorem box27686_20_gram1660_run : box27686_20_gram1659_left.bind (run row27686Orientation.signs 42 0x86b996b898b6967586217621984061a595719731a62184a09740213084938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a371537170313270) = box27686_20_gram1660_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967586217621984061a595719731a62184a09740213084938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a371537170313270 box27686_20_gram1660_run0_eq (box27686_20_gram1660_run32_eq)

def box27686_20_gram1660 : Tree 12 := .close 42 0x86b996b898b6967586217621984061a595719731a62184a09740213084938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a371537170313270
private theorem box27686_20_gram1660_checked : box27686_20_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1659_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1660_run (by decide +kernel)

private def box27686_20_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1659_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b896756175984395718621762184a0213061a584938193827380739753a653765395439143635252a1957198a03270a940213043a732a787a35273a0738073975391436372a072a371537170313270))).map Grid.toRows)
private def box27686_20_gram1661_run0 : Option (Grid 12) := box27686_20_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1661_run0_eq : (box27686_20_gram1659_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b896756175984395718621762184a0213061a584938193827380739753a653765395439143635252a1957198a03270a940213043a732a787a35273a0738073975391436372a072a371537170313270)) = box27686_20_gram1661_run0 := by decide +kernel

private def box27686_20_gram1661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1661_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b896756175984395718621762184a0))).map Grid.toRows)
private def box27686_20_gram1661_run32 : Option (Grid 12) := box27686_20_gram1661_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1661_run32_eq : (box27686_20_gram1661_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b896756175984395718621762184a0)) = box27686_20_gram1661_run32 := by decide +kernel

private theorem box27686_20_gram1661_run : box27686_20_gram1659_right.bind (run row27686Orientation.signs 44 0x81628132826186b996b896756175984395718621762184a0213061a584938193827380739753a653765395439143635252a1957198a03270a940213043a732a787a35273a0738073975391436372a072a371537170313270) = box27686_20_gram1661_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81628132826186b996b896756175984395718621762184a0213061a584938193827380739753a653765395439143635252a1957198a03270a940213043a732a787a35273a0738073975391436372a072a371537170313270 box27686_20_gram1661_run0_eq (box27686_20_gram1661_run32_eq)

def box27686_20_gram1661 : Tree 12 := .close 44 0x81628132826186b996b896756175984395718621762184a0213061a584938193827380739753a653765395439143635252a1957198a03270a940213043a732a787a35273a0738073975391436372a072a371537170313270
private theorem box27686_20_gram1661_checked : box27686_20_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1659_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1661_run (by decide +kernel)

def box27686_20_gram1659 : Tree 12 := .split 16 0x7653637276536372765363725371403143a732a787a3a07375a154a1a471a371 3 7 (94807086472966) box27686_20_gram1660 box27686_20_gram1661
private theorem box27686_20_gram1659_checked : box27686_20_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1651_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1659_run box27686_20_gram1659_left_eq box27686_20_gram1659_right_eq box27686_20_gram1660_checked box27686_20_gram1661_checked

def box27686_20_gram1651 : Tree 12 := .split 2 0x32707031 1 10 (127490167093844) box27686_20_gram1652 box27686_20_gram1659
private theorem box27686_20_gram1651_checked : box27686_20_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1643_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1651_run box27686_20_gram1651_left_eq box27686_20_gram1651_right_eq box27686_20_gram1652_checked box27686_20_gram1659_checked

def box27686_20_gram1643 : Tree 12 := .split 6 0x923095415431327043717031 1 7 (-58767201607449) box27686_20_gram1644 box27686_20_gram1651
theorem box27686_20_gram1643_checked : box27686_20_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1642_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1643_run box27686_20_gram1643_left_eq box27686_20_gram1643_right_eq box27686_20_gram1644_checked box27686_20_gram1651_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
