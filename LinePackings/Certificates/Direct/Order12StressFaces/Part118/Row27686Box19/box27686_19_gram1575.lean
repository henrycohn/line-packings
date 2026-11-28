module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1574_left.bind (run row27686Orientation.signs 4 0x9230954191434371))).map Grid.toRows)
private def box27686_19_gram1575_run0 : Option (Grid 12) := box27686_19_gram1575_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1575_run0_eq : (box27686_19_gram1574_left.bind (run row27686Orientation.signs 4 0x9230954191434371)) = box27686_19_gram1575_run0 := by decide +kernel

private theorem box27686_19_gram1575_run : box27686_19_gram1574_left.bind (run row27686Orientation.signs 4 0x9230954191434371) = box27686_19_gram1575_run0 :=
  box27686_19_gram1575_run0_eq

private def box27686_19_gram1575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1575_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1575_left : Option (Grid 12) := box27686_19_gram1575_leftRows.map Grid.ofRows
private theorem box27686_19_gram1575_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1575_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1575_left := by decide +kernel

private def box27686_19_gram1575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1575_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1575_right : Option (Grid 12) := box27686_19_gram1575_rightRows.map Grid.ofRows
private theorem box27686_19_gram1575_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1575_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1575_right := by decide +kernel

private def box27686_19_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1575_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031))).map Grid.toRows)
private def box27686_19_gram1576_run0 : Option (Grid 12) := box27686_19_gram1576_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1576_run0_eq : (box27686_19_gram1575_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031)) = box27686_19_gram1576_run0 := by decide +kernel

private theorem box27686_19_gram1576_run : box27686_19_gram1575_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031) = box27686_19_gram1576_run0 :=
  box27686_19_gram1576_run0_eq

private def box27686_19_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1576_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1576_left : Option (Grid 12) := box27686_19_gram1576_leftRows.map Grid.ofRows
private theorem box27686_19_gram1576_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1576_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1576_left := by decide +kernel

private def box27686_19_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1576_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1576_right : Option (Grid 12) := box27686_19_gram1576_rightRows.map Grid.ofRows
private theorem box27686_19_gram1576_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1576_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1576_right := by decide +kernel

private def box27686_19_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1576_left.bind (run row27686Orientation.signs 17 0x87a184a032708493819380739143705198a0a94087a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1577_run0 : Option (Grid 12) := box27686_19_gram1577_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1577_run0_eq : (box27686_19_gram1576_left.bind (run row27686Orientation.signs 17 0x87a184a032708493819380739143705198a0a94087a380a3a07375a1a471a371a051)) = box27686_19_gram1577_run0 := by decide +kernel

private theorem box27686_19_gram1577_run : box27686_19_gram1576_left.bind (run row27686Orientation.signs 17 0x87a184a032708493819380739143705198a0a94087a380a3a07375a1a471a371a051) = box27686_19_gram1577_run0 :=
  box27686_19_gram1577_run0_eq

private def box27686_19_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1577_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1577_left : Option (Grid 12) := box27686_19_gram1577_leftRows.map Grid.ofRows
private theorem box27686_19_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1577_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1577_left := by decide +kernel

private def box27686_19_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1577_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1577_right : Option (Grid 12) := box27686_19_gram1577_rightRows.map Grid.ofRows
private theorem box27686_19_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1577_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1577_right := by decide +kernel

private def box27686_19_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1577_left.bind (run row27686Orientation.signs 32 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398b1849174849381939783a273827352738073765391436372615287a1403184a021a03270984043a784938193a2735273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1578_run0 : Option (Grid 12) := box27686_19_gram1578_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1578_run0_eq : (box27686_19_gram1577_left.bind (run row27686Orientation.signs 32 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398b1849174849381939783a273827352738073765391436372615287a1403184a021a03270984043a784938193a2735273a07380739143a3715371437170313270)) = box27686_19_gram1578_run0 := by decide +kernel

private def box27686_19_gram1578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1578_run0.bind (run row27686Orientation.signs 24 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398))).map Grid.toRows)
private def box27686_19_gram1578_run32 : Option (Grid 12) := box27686_19_gram1578_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1578_run32_eq : (box27686_19_gram1578_run0.bind (run row27686Orientation.signs 24 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398)) = box27686_19_gram1578_run32 := by decide +kernel

private theorem box27686_19_gram1578_run : box27686_19_gram1577_left.bind (run row27686Orientation.signs 56 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398b1849174849381939783a273827352738073765391436372615287a1403184a021a03270984043a784938193a2735273a07380739143a3715371437170313270) = box27686_19_gram1578_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398b1849174849381939783a273827352738073765391436372615287a1403184a021a03270984043a784938193a2735273a07380739143a3715371437170313270 box27686_19_gram1578_run0_eq (box27686_19_gram1578_run32_eq)

def box27686_19_gram1578 : Tree 12 := .close 56 0x21b6617576929672b28182719741873192a0a98096b8b198917481939783b1839173615287a190318621a9409840b398b1849174849381939783a273827352738073765391436372615287a1403184a021a03270984043a784938193a2735273a07380739143a3715371437170313270
private theorem box27686_19_gram1578_checked : box27686_19_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1577_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1578_run (by decide +kernel)

private def box27686_19_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1577_right.bind (run row27686Orientation.signs 32 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130b398b1849174849381939783a273827380737653984391436372615287a1403184a082a03270213043a781935273a07380739143a37153714371327175317031))).map Grid.toRows)
private def box27686_19_gram1579_run0 : Option (Grid 12) := box27686_19_gram1579_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1579_run0_eq : (box27686_19_gram1577_right.bind (run row27686Orientation.signs 32 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130b398b1849174849381939783a273827380737653984391436372615287a1403184a082a03270213043a781935273a07380739143a37153714371327175317031)) = box27686_19_gram1579_run0 := by decide +kernel

private def box27686_19_gram1579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1579_run0.bind (run row27686Orientation.signs 32 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130))).map Grid.toRows)
private def box27686_19_gram1579_run32 : Option (Grid 12) := box27686_19_gram1579_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1579_run32_eq : (box27686_19_gram1579_run0.bind (run row27686Orientation.signs 32 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130)) = box27686_19_gram1579_run32 := by decide +kernel

private theorem box27686_19_gram1579_run : box27686_19_gram1577_right.bind (run row27686Orientation.signs 64 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130b398b1849174849381939783a273827380737653984391436372615287a1403184a082a03270213043a781935273a07380739143a37153714371327175317031) = box27686_19_gram1579_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130b398b1849174849381939783a273827380737653984391436372615287a1403184a082a03270213043a781935273a07380739143a37153714371327175317031 box27686_19_gram1579_run0_eq (box27686_19_gram1579_run32_eq)

def box27686_19_gram1579 : Tree 12 := .close 64 0x81b6b1767695967586756175b7939783b18385738173b16287a1b781b28182618731762186b996b896a561a58193b1839571a6218621a980a940984097402130b398b1849174849381939783a273827380737653984391436372615287a1403184a082a03270213043a781935273a07380739143a37153714371327175317031
private theorem box27686_19_gram1579_checked : box27686_19_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1577_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1579_run (by decide +kernel)

def box27686_19_gram1577 : Tree 12 := .split 17 0x87a184a032708493819380739143705198a0a94087a380a3a07375a1a471a371a051 3 7 (94484908982472) box27686_19_gram1578 box27686_19_gram1579
private theorem box27686_19_gram1577_checked : box27686_19_gram1577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1576_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1577_run box27686_19_gram1577_left_eq box27686_19_gram1577_right_eq box27686_19_gram1578_checked box27686_19_gram1579_checked

private def box27686_19_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1576_right.bind (run row27686Orientation.signs 13 0x98a03270a9405471705143a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1580_run0 : Option (Grid 12) := box27686_19_gram1580_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1580_run0_eq : (box27686_19_gram1576_right.bind (run row27686Orientation.signs 13 0x98a03270a9405471705143a787a380a3a07375a1a471a371a051)) = box27686_19_gram1580_run0 := by decide +kernel

private theorem box27686_19_gram1580_run : box27686_19_gram1576_right.bind (run row27686Orientation.signs 13 0x98a03270a9405471705143a787a380a3a07375a1a471a371a051) = box27686_19_gram1580_run0 :=
  box27686_19_gram1580_run0_eq

private def box27686_19_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1580_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1580_left : Option (Grid 12) := box27686_19_gram1580_leftRows.map Grid.ofRows
private theorem box27686_19_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1580_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1580_left := by decide +kernel

private def box27686_19_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1580_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1580_right : Option (Grid 12) := box27686_19_gram1580_rightRows.map Grid.ofRows
private theorem box27686_19_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1580_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1580_right := by decide +kernel

private def box27686_19_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1580_left.bind (run row27686Orientation.signs 32 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a082a09740213084938193a27352738073954391436372615287a19571a0519741503140313270213043a732a781935273765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1581_run0 : Option (Grid 12) := box27686_19_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1581_run0_eq : (box27686_19_gram1580_left.bind (run row27686Orientation.signs 32 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a082a09740213084938193a27352738073954391436372615287a19571a0519741503140313270213043a732a781935273765391436372a3715371437170313270)) = box27686_19_gram1581_run0 := by decide +kernel

private def box27686_19_gram1581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1581_run0.bind (run row27686Orientation.signs 21 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a0))).map Grid.toRows)
private def box27686_19_gram1581_run32 : Option (Grid 12) := box27686_19_gram1581_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1581_run32_eq : (box27686_19_gram1581_run0.bind (run row27686Orientation.signs 21 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a0)) = box27686_19_gram1581_run32 := by decide +kernel

private theorem box27686_19_gram1581_run : box27686_19_gram1580_left.bind (run row27686Orientation.signs 53 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a082a09740213084938193a27352738073954391436372615287a19571a0519741503140313270213043a732a781935273765391436372a3715371437170313270) = box27686_19_gram1581_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a082a09740213084938193a27352738073954391436372615287a19571a0519741503140313270213043a732a781935273765391436372a3715371437170313270 box27686_19_gram1581_run0_eq (box27686_19_gram1581_run32_eq)

def box27686_19_gram1581 : Tree 12 := .close 53 0x409898b6967598438621762184a096b882a761a5978382738073a65376539843635287a18741862184a082a09740213084938193a27352738073954391436372615287a19571a0519741503140313270213043a732a781935273765391436372a3715371437170313270
private theorem box27686_19_gram1581_checked : box27686_19_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1580_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1581_run (by decide +kernel)

private def box27686_19_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1580_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a09740213086b943a761a596a38193a273a6537653984395439143804363529571a4515431403184a0327043a732a7a67584935273a0738073975391436372a371637153713271705175317031))).map Grid.toRows)
private def box27686_19_gram1582_run0 : Option (Grid 12) := box27686_19_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1582_run0_eq : (box27686_19_gram1580_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a09740213086b943a761a596a38193a273a6537653984395439143804363529571a4515431403184a0327043a732a7a67584935273a0738073975391436372a371637153713271705175317031)) = box27686_19_gram1582_run0 := by decide +kernel

private def box27686_19_gram1582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1582_run0.bind (run row27686Orientation.signs 13 0x98b6967598438621762184a082a09740213086b943a761a596a3))).map Grid.toRows)
private def box27686_19_gram1582_run32 : Option (Grid 12) := box27686_19_gram1582_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1582_run32_eq : (box27686_19_gram1582_run0.bind (run row27686Orientation.signs 13 0x98b6967598438621762184a082a09740213086b943a761a596a3)) = box27686_19_gram1582_run32 := by decide +kernel

private theorem box27686_19_gram1582_run : box27686_19_gram1580_right.bind (run row27686Orientation.signs 45 0x98b6967598438621762184a082a09740213086b943a761a596a38193a273a6537653984395439143804363529571a4515431403184a0327043a732a7a67584935273a0738073975391436372a371637153713271705175317031) = box27686_19_gram1582_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b6967598438621762184a082a09740213086b943a761a596a38193a273a6537653984395439143804363529571a4515431403184a0327043a732a7a67584935273a0738073975391436372a371637153713271705175317031 box27686_19_gram1582_run0_eq (box27686_19_gram1582_run32_eq)

def box27686_19_gram1582 : Tree 12 := .close 45 0x98b6967598438621762184a082a09740213086b943a761a596a38193a273a6537653984395439143804363529571a4515431403184a0327043a732a7a67584935273a0738073975391436372a371637153713271705175317031
private theorem box27686_19_gram1582_checked : box27686_19_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1580_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1582_run (by decide +kernel)

def box27686_19_gram1580 : Tree 12 := .split 13 0x98a03270a9405471705143a787a380a3a07375a1a471a371a051 3 7 (94484908982472) box27686_19_gram1581 box27686_19_gram1582
private theorem box27686_19_gram1580_checked : box27686_19_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1576_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1580_run box27686_19_gram1580_left_eq box27686_19_gram1580_right_eq box27686_19_gram1581_checked box27686_19_gram1582_checked

def box27686_19_gram1576 : Tree 12 := .split 7 0x5031403153714371327175317031 1 10 (127148088925996) box27686_19_gram1577 box27686_19_gram1580
private theorem box27686_19_gram1576_checked : box27686_19_gram1576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1575_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1576_run box27686_19_gram1576_left_eq box27686_19_gram1576_right_eq box27686_19_gram1577_checked box27686_19_gram1580_checked

private def box27686_19_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1575_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_19_gram1583_run0 : Option (Grid 12) := box27686_19_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1583_run0_eq : (box27686_19_gram1575_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_19_gram1583_run0 := by decide +kernel

private theorem box27686_19_gram1583_run : box27686_19_gram1575_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_19_gram1583_run0 :=
  box27686_19_gram1583_run0_eq

private def box27686_19_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1583_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1583_left : Option (Grid 12) := box27686_19_gram1583_leftRows.map Grid.ofRows
private theorem box27686_19_gram1583_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1583_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1583_left := by decide +kernel

private def box27686_19_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1583_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1583_right : Option (Grid 12) := box27686_19_gram1583_rightRows.map Grid.ofRows
private theorem box27686_19_gram1583_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1583_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1583_right := by decide +kernel

private def box27686_19_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1583_left.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371))).map Grid.toRows)
private def box27686_19_gram1584_run0 : Option (Grid 12) := box27686_19_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1584_run0_eq : (box27686_19_gram1583_left.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371)) = box27686_19_gram1584_run0 := by decide +kernel

private theorem box27686_19_gram1584_run : box27686_19_gram1583_left.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371) = box27686_19_gram1584_run0 :=
  box27686_19_gram1584_run0_eq

private def box27686_19_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1584_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1584_left : Option (Grid 12) := box27686_19_gram1584_leftRows.map Grid.ofRows
private theorem box27686_19_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1584_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1584_left := by decide +kernel

private def box27686_19_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1584_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1584_right : Option (Grid 12) := box27686_19_gram1584_rightRows.map Grid.ofRows
private theorem box27686_19_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1584_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1584_right := by decide +kernel

private def box27686_19_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1584_left.bind (run row27686Orientation.signs 32 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a0978382738073769287a1957192a0a940849381939783a27352739143904387a19731403121a0327043a732a78193a983a273a0739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1585_run0 : Option (Grid 12) := box27686_19_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1585_run0_eq : (box27686_19_gram1584_left.bind (run row27686Orientation.signs 32 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a0978382738073769287a1957192a0a940849381939783a27352739143904387a19731403121a0327043a732a78193a983a273a0739143a072a3715371437170313270)) = box27686_19_gram1585_run0 := by decide +kernel

private def box27686_19_gram1585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1585_run0.bind (run row27686Orientation.signs 20 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a09783))).map Grid.toRows)
private def box27686_19_gram1585_run32 : Option (Grid 12) := box27686_19_gram1585_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1585_run32_eq : (box27686_19_gram1585_run0.bind (run row27686Orientation.signs 20 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a09783)) = box27686_19_gram1585_run32 := by decide +kernel

private theorem box27686_19_gram1585_run : box27686_19_gram1584_left.bind (run row27686Orientation.signs 52 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a0978382738073769287a1957192a0a940849381939783a27352739143904387a19731403121a0327043a732a78193a983a273a0739143a072a3715371437170313270) = box27686_19_gram1585_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a0978382738073769287a1957192a0a940849381939783a27352739143904387a19731403121a0327043a732a78193a983a273a0739143a072a3715371437170313270 box27686_19_gram1585_run0_eq (box27686_19_gram1585_run32_eq)

def box27686_19_gram1585 : Tree 12 := .close 52 0x98b696758621762196b861757692862196b861a5a621862161a5a65363529840637284a082a0978382738073769287a1957192a0a940849381939783a27352739143904387a19731403121a0327043a732a78193a983a273a0739143a072a3715371437170313270
private theorem box27686_19_gram1585_checked : box27686_19_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1584_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1585_run (by decide +kernel)

private def box27686_19_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1584_right.bind (run row27686Orientation.signs 13 0x978387a181937653914363724031327043a732a7a37153717031))).map Grid.toRows)
private def box27686_19_gram1586_run0 : Option (Grid 12) := box27686_19_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1586_run0_eq : (box27686_19_gram1584_right.bind (run row27686Orientation.signs 13 0x978387a181937653914363724031327043a732a7a37153717031)) = box27686_19_gram1586_run0 := by decide +kernel

private theorem box27686_19_gram1586_run : box27686_19_gram1584_right.bind (run row27686Orientation.signs 13 0x978387a181937653914363724031327043a732a7a37153717031) = box27686_19_gram1586_run0 :=
  box27686_19_gram1586_run0_eq

private def box27686_19_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1586_run0 0 0 1 7 (-52552089449999) false).map Grid.toRows)
private def box27686_19_gram1586_left : Option (Grid 12) := box27686_19_gram1586_leftRows.map Grid.ofRows
private theorem box27686_19_gram1586_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1586_run0 0 0 1 7 (-52552089449999) false = box27686_19_gram1586_left := by decide +kernel

private def box27686_19_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1586_run0 0 0 1 7 (-52552089449999) true).map Grid.toRows)
private def box27686_19_gram1586_right : Option (Grid 12) := box27686_19_gram1586_rightRows.map Grid.ofRows
private theorem box27686_19_gram1586_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1586_run0 0 0 1 7 (-52552089449999) true = box27686_19_gram1586_right := by decide +kernel

private def box27686_19_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1586_left.bind (run row27686Orientation.signs 32 0x86216180213086b960a996b861a596a386738073a6539843804376929672635287a184a092a03270a94043a732a7a67584938193a9839783a27382735273a073807391439043a072607287a175a1a471a37163715371437197417031))).map Grid.toRows)
private def box27686_19_gram1587_run0 : Option (Grid 12) := box27686_19_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1587_run0_eq : (box27686_19_gram1586_left.bind (run row27686Orientation.signs 32 0x86216180213086b960a996b861a596a386738073a6539843804376929672635287a184a092a03270a94043a732a7a67584938193a9839783a27382735273a073807391439043a072607287a175a1a471a37163715371437197417031)) = box27686_19_gram1587_run0 := by decide +kernel

private def box27686_19_gram1587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1587_run0.bind (run row27686Orientation.signs 14 0x86216180213086b960a996b861a596a386738073a653984380437692))).map Grid.toRows)
private def box27686_19_gram1587_run32 : Option (Grid 12) := box27686_19_gram1587_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1587_run32_eq : (box27686_19_gram1587_run0.bind (run row27686Orientation.signs 14 0x86216180213086b960a996b861a596a386738073a653984380437692)) = box27686_19_gram1587_run32 := by decide +kernel

private theorem box27686_19_gram1587_run : box27686_19_gram1586_left.bind (run row27686Orientation.signs 46 0x86216180213086b960a996b861a596a386738073a6539843804376929672635287a184a092a03270a94043a732a7a67584938193a9839783a27382735273a073807391439043a072607287a175a1a471a37163715371437197417031) = box27686_19_gram1587_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86216180213086b960a996b861a596a386738073a6539843804376929672635287a184a092a03270a94043a732a7a67584938193a9839783a27382735273a073807391439043a072607287a175a1a471a37163715371437197417031 box27686_19_gram1587_run0_eq (box27686_19_gram1587_run32_eq)

def box27686_19_gram1587 : Tree 12 := .close 46 0x86216180213086b960a996b861a596a386738073a6539843804376929672635287a184a092a03270a94043a732a7a67584938193a9839783a27382735273a073807391439043a072607287a175a1a471a37163715371437197417031
private theorem box27686_19_gram1587_checked : box27686_19_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1586_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1587_run (by decide +kernel)

private def box27686_19_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1586_right.bind (run row27686Orientation.signs 32 0x8261213086b996b821a761758673a27382736173984376929672635287a1537184a092a03270a940632043a732a78193a983a2735273a073807391439043a072607275a1a471a3716371437197417031))).map Grid.toRows)
private def box27686_19_gram1588_run0 : Option (Grid 12) := box27686_19_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1588_run0_eq : (box27686_19_gram1586_right.bind (run row27686Orientation.signs 32 0x8261213086b996b821a761758673a27382736173984376929672635287a1537184a092a03270a940632043a732a78193a983a2735273a073807391439043a072607275a1a471a3716371437197417031)) = box27686_19_gram1588_run0 := by decide +kernel

private def box27686_19_gram1588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1588_run0.bind (run row27686Orientation.signs 8 0x8261213086b996b821a761758673a273))).map Grid.toRows)
private def box27686_19_gram1588_run32 : Option (Grid 12) := box27686_19_gram1588_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1588_run32_eq : (box27686_19_gram1588_run0.bind (run row27686Orientation.signs 8 0x8261213086b996b821a761758673a273)) = box27686_19_gram1588_run32 := by decide +kernel

private theorem box27686_19_gram1588_run : box27686_19_gram1586_right.bind (run row27686Orientation.signs 40 0x8261213086b996b821a761758673a27382736173984376929672635287a1537184a092a03270a940632043a732a78193a983a2735273a073807391439043a072607275a1a471a3716371437197417031) = box27686_19_gram1588_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8261213086b996b821a761758673a27382736173984376929672635287a1537184a092a03270a940632043a732a78193a983a2735273a073807391439043a072607275a1a471a3716371437197417031 box27686_19_gram1588_run0_eq (box27686_19_gram1588_run32_eq)

def box27686_19_gram1588 : Tree 12 := .close 40 0x8261213086b996b821a761758673a27382736173984376929672635287a1537184a092a03270a940632043a732a78193a983a2735273a073807391439043a072607275a1a471a3716371437197417031
private theorem box27686_19_gram1588_checked : box27686_19_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1586_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1588_run (by decide +kernel)

def box27686_19_gram1586 : Tree 12 := .split 13 0x978387a181937653914363724031327043a732a7a37153717031 1 7 (-52552089449999) box27686_19_gram1587 box27686_19_gram1588
private theorem box27686_19_gram1586_checked : box27686_19_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1584_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1586_run box27686_19_gram1586_left_eq box27686_19_gram1586_right_eq box27686_19_gram1587_checked box27686_19_gram1588_checked

def box27686_19_gram1584 : Tree 12 := .split 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371 3 7 (94484908982472) box27686_19_gram1585 box27686_19_gram1586
private theorem box27686_19_gram1584_checked : box27686_19_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1583_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1584_run box27686_19_gram1584_left_eq box27686_19_gram1584_right_eq box27686_19_gram1585_checked box27686_19_gram1586_checked

private def box27686_19_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1583_right.bind (run row27686Orientation.signs 14 0x765363727653637254715371403143a732a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_19_gram1589_run0 : Option (Grid 12) := box27686_19_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1589_run0_eq : (box27686_19_gram1583_right.bind (run row27686Orientation.signs 14 0x765363727653637254715371403143a732a787a3a07375a1a471a371)) = box27686_19_gram1589_run0 := by decide +kernel

private theorem box27686_19_gram1589_run : box27686_19_gram1583_right.bind (run row27686Orientation.signs 14 0x765363727653637254715371403143a732a787a3a07375a1a471a371) = box27686_19_gram1589_run0 :=
  box27686_19_gram1589_run0_eq

private def box27686_19_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1589_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1589_left : Option (Grid 12) := box27686_19_gram1589_leftRows.map Grid.ofRows
private theorem box27686_19_gram1589_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1589_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1589_left := by decide +kernel

private def box27686_19_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1589_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1589_right : Option (Grid 12) := box27686_19_gram1589_rightRows.map Grid.ofRows
private theorem box27686_19_gram1589_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1589_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1589_right := by decide +kernel

private def box27686_19_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1589_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586217621984061a595719731a62184a09740213021a784938193a27382738073914390436152a0515031403198a03270a940213043a732a787a352738073a072a37170313270))).map Grid.toRows)
private def box27686_19_gram1590_run0 : Option (Grid 12) := box27686_19_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1590_run0_eq : (box27686_19_gram1589_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586217621984061a595719731a62184a09740213021a784938193a27382738073914390436152a0515031403198a03270a940213043a732a787a352738073a072a37170313270)) = box27686_19_gram1590_run0 := by decide +kernel

private def box27686_19_gram1590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1590_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375862176219840))).map Grid.toRows)
private def box27686_19_gram1590_run32 : Option (Grid 12) := box27686_19_gram1590_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1590_run32_eq : (box27686_19_gram1590_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375862176219840)) = box27686_19_gram1590_run32 := by decide +kernel

private theorem box27686_19_gram1590_run : box27686_19_gram1589_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b69675637586217621984061a595719731a62184a09740213021a784938193a27382738073914390436152a0515031403198a03270a940213043a732a787a352738073a072a37170313270) = box27686_19_gram1590_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b69675637586217621984061a595719731a62184a09740213021a784938193a27382738073914390436152a0515031403198a03270a940213043a732a787a352738073a072a37170313270 box27686_19_gram1590_run0_eq (box27686_19_gram1590_run32_eq)

def box27686_19_gram1590 : Tree 12 := .close 41 0x63b996b8b39898b69675637586217621984061a595719731a62184a09740213021a784938193a27382738073914390436152a0515031403198a03270a940213043a732a787a352738073a072a37170313270
private theorem box27686_19_gram1590_checked : box27686_19_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1589_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1590_run (by decide +kernel)

private def box27686_19_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1589_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759843957197418621762184a082a061a584938193a27382738073a653765395439143635252a19571403198a03270a9409740213043a732a787a35273a073807391436372a072a3715371973170313270))).map Grid.toRows)
private def box27686_19_gram1591_run0 : Option (Grid 12) := box27686_19_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1591_run0_eq : (box27686_19_gram1589_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759843957197418621762184a082a061a584938193a27382738073a653765395439143635252a19571403198a03270a9409740213043a732a787a35273a073807391436372a072a3715371973170313270)) = box27686_19_gram1591_run0 := by decide +kernel

private def box27686_19_gram1591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1591_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b6967561759843957197418621762184a082a061a5))).map Grid.toRows)
private def box27686_19_gram1591_run32 : Option (Grid 12) := box27686_19_gram1591_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1591_run32_eq : (box27686_19_gram1591_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b6967561759843957197418621762184a082a061a5)) = box27686_19_gram1591_run32 := by decide +kernel

private theorem box27686_19_gram1591_run : box27686_19_gram1589_right.bind (run row27686Orientation.signs 46 0x862186b996b898b6967561759843957197418621762184a082a061a584938193a27382738073a653765395439143635252a19571403198a03270a9409740213043a732a787a35273a073807391436372a072a3715371973170313270) = box27686_19_gram1591_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b898b6967561759843957197418621762184a082a061a584938193a27382738073a653765395439143635252a19571403198a03270a9409740213043a732a787a35273a073807391436372a072a3715371973170313270 box27686_19_gram1591_run0_eq (box27686_19_gram1591_run32_eq)

def box27686_19_gram1591 : Tree 12 := .close 46 0x862186b996b898b6967561759843957197418621762184a082a061a584938193a27382738073a653765395439143635252a19571403198a03270a9409740213043a732a787a35273a073807391436372a072a3715371973170313270
private theorem box27686_19_gram1591_checked : box27686_19_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1589_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1591_run (by decide +kernel)

def box27686_19_gram1589 : Tree 12 := .split 14 0x765363727653637254715371403143a732a787a3a07375a1a471a371 3 7 (94484908982472) box27686_19_gram1590 box27686_19_gram1591
private theorem box27686_19_gram1589_checked : box27686_19_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1583_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1589_run box27686_19_gram1589_left_eq box27686_19_gram1589_right_eq box27686_19_gram1590_checked box27686_19_gram1591_checked

def box27686_19_gram1583 : Tree 12 := .split 2 0x32707031 1 10 (127148088925996) box27686_19_gram1584 box27686_19_gram1589
private theorem box27686_19_gram1583_checked : box27686_19_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1575_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1583_run box27686_19_gram1583_left_eq box27686_19_gram1583_right_eq box27686_19_gram1584_checked box27686_19_gram1589_checked

def box27686_19_gram1575 : Tree 12 := .split 4 0x9230954191434371 1 7 (-58290243255845) box27686_19_gram1576 box27686_19_gram1583
theorem box27686_19_gram1575_checked : box27686_19_gram1575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1574_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1575_run box27686_19_gram1575_left_eq box27686_19_gram1575_right_eq box27686_19_gram1576_checked box27686_19_gram1583_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
