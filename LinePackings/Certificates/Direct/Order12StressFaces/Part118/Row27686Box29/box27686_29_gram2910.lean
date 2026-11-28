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
private def box27686_29_gram2910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2909_left.bind (run row27686Orientation.signs 2 0x75a13271))).map Grid.toRows)
private def box27686_29_gram2910_run0 : Option (Grid 12) := box27686_29_gram2910_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2910_run0_eq : (box27686_29_gram2909_left.bind (run row27686Orientation.signs 2 0x75a13271)) = box27686_29_gram2910_run0 := by decide +kernel

private theorem box27686_29_gram2910_run : box27686_29_gram2909_left.bind (run row27686Orientation.signs 2 0x75a13271) = box27686_29_gram2910_run0 :=
  box27686_29_gram2910_run0_eq

private def box27686_29_gram2910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2910_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram2910_left : Option (Grid 12) := box27686_29_gram2910_leftRows.map Grid.ofRows
private theorem box27686_29_gram2910_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2910_run0 0 0 3 7 (103608754035414) false = box27686_29_gram2910_left := by decide +kernel

private def box27686_29_gram2910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2910_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram2910_right : Option (Grid 12) := box27686_29_gram2910_rightRows.map Grid.ofRows
private theorem box27686_29_gram2910_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2910_run0 0 0 3 7 (103608754035414) true = box27686_29_gram2910_right := by decide +kernel

private theorem box27686_29_gram2911_run : box27686_29_gram2910_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2910_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2910_left

private def box27686_29_gram2911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2910_left 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2911_left : Option (Grid 12) := box27686_29_gram2911_leftRows.map Grid.ofRows
private theorem box27686_29_gram2911_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2910_left 0 0 1 10 (130578416770589) false = box27686_29_gram2911_left := by decide +kernel

private def box27686_29_gram2911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2910_left 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2911_right : Option (Grid 12) := box27686_29_gram2911_rightRows.map Grid.ofRows
private theorem box27686_29_gram2911_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2910_left 0 0 1 10 (130578416770589) true = box27686_29_gram2911_right := by decide +kernel

private def box27686_29_gram2912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2911_left.bind (run row27686Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27686_29_gram2912_run0 : Option (Grid 12) := box27686_29_gram2912_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2912_run0_eq : (box27686_29_gram2911_left.bind (run row27686Orientation.signs 2 0x50737051)) = box27686_29_gram2912_run0 := by decide +kernel

private theorem box27686_29_gram2912_run : box27686_29_gram2911_left.bind (run row27686Orientation.signs 2 0x50737051) = box27686_29_gram2912_run0 :=
  box27686_29_gram2912_run0_eq

private def box27686_29_gram2912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2912_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2912_left : Option (Grid 12) := box27686_29_gram2912_leftRows.map Grid.ofRows
private theorem box27686_29_gram2912_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2912_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2912_left := by decide +kernel

private def box27686_29_gram2912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2912_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2912_right : Option (Grid 12) := box27686_29_gram2912_rightRows.map Grid.ofRows
private theorem box27686_29_gram2912_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2912_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2912_right := by decide +kernel

private def box27686_29_gram2913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2912_left.bind (run row27686Orientation.signs 32 0x804363727653637284a076538043637284a0213052734351a0515031327080735471537170515031403184a743a787a3a27375a1a471a3715371327175317031))).map Grid.toRows)
private def box27686_29_gram2913_run0 : Option (Grid 12) := box27686_29_gram2913_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2913_run0_eq : (box27686_29_gram2912_left.bind (run row27686Orientation.signs 32 0x804363727653637284a076538043637284a0213052734351a0515031327080735471537170515031403184a743a787a3a27375a1a471a3715371327175317031)) = box27686_29_gram2913_run0 := by decide +kernel

private theorem box27686_29_gram2913_run : box27686_29_gram2912_left.bind (run row27686Orientation.signs 32 0x804363727653637284a076538043637284a0213052734351a0515031327080735471537170515031403184a743a787a3a27375a1a471a3715371327175317031) = box27686_29_gram2913_run0 :=
  box27686_29_gram2913_run0_eq

private def box27686_29_gram2913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2913_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2913_left : Option (Grid 12) := box27686_29_gram2913_leftRows.map Grid.ofRows
private theorem box27686_29_gram2913_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2913_run0 0 0 3 7 (97735383607242) false = box27686_29_gram2913_left := by decide +kernel

private def box27686_29_gram2913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2913_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2913_right : Option (Grid 12) := box27686_29_gram2913_rightRows.map Grid.ofRows
private theorem box27686_29_gram2913_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2913_run0 0 0 3 7 (97735383607242) true = box27686_29_gram2913_right := by decide +kernel

private def box27686_29_gram2914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2913_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a09740807376539543914363526152957140319740213043a787a381935273a07397539143a37153714371703132709840))).map Grid.toRows)
private def box27686_29_gram2914_run0 : Option (Grid 12) := box27686_29_gram2914_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2914_run0_eq : (box27686_29_gram2913_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a09740807376539543914363526152957140319740213043a787a381935273a07397539143a37153714371703132709840)) = box27686_29_gram2914_run0 := by decide +kernel

private def box27686_29_gram2914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2914_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967598438621762184a082a086b99675))).map Grid.toRows)
private def box27686_29_gram2914_run32 : Option (Grid 12) := box27686_29_gram2914_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2914_run32_eq : (box27686_29_gram2914_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967598438621762184a082a086b99675)) = box27686_29_gram2914_run32 := by decide +kernel

private theorem box27686_29_gram2914_run : box27686_29_gram2913_left.bind (run row27686Orientation.signs 43 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a09740807376539543914363526152957140319740213043a787a381935273a07397539143a37153714371703132709840) = box27686_29_gram2914_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a09740807376539543914363526152957140319740213043a787a381935273a07397539143a37153714371703132709840 box27686_29_gram2914_run0_eq (box27686_29_gram2914_run32_eq)

def box27686_29_gram2914 : Tree 12 := .close 43 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a09740807376539543914363526152957140319740213043a787a381935273a07397539143a37153714371703132709840
private theorem box27686_29_gram2914_checked : box27686_29_gram2914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2913_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2914_run (by decide +kernel)

private def box27686_29_gram2915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2913_right.bind (run row27686Orientation.signs 32 0x98b69675984395438621762184a082a0213086b943a7967561758193a07380739753984395439143a271a451954154314031762187a084a03270213043a7a3758073765363526152a3715371527132717531703187a09840))).map Grid.toRows)
private def box27686_29_gram2915_run0 : Option (Grid 12) := box27686_29_gram2915_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2915_run0_eq : (box27686_29_gram2913_right.bind (run row27686Orientation.signs 32 0x98b69675984395438621762184a082a0213086b943a7967561758193a07380739753984395439143a271a451954154314031762187a084a03270213043a7a3758073765363526152a3715371527132717531703187a09840)) = box27686_29_gram2915_run0 := by decide +kernel

private def box27686_29_gram2915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2915_run0.bind (run row27686Orientation.signs 12 0x98b69675984395438621762184a082a0213086b943a79675))).map Grid.toRows)
private def box27686_29_gram2915_run32 : Option (Grid 12) := box27686_29_gram2915_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2915_run32_eq : (box27686_29_gram2915_run0.bind (run row27686Orientation.signs 12 0x98b69675984395438621762184a082a0213086b943a79675)) = box27686_29_gram2915_run32 := by decide +kernel

private theorem box27686_29_gram2915_run : box27686_29_gram2913_right.bind (run row27686Orientation.signs 44 0x98b69675984395438621762184a082a0213086b943a7967561758193a07380739753984395439143a271a451954154314031762187a084a03270213043a7a3758073765363526152a3715371527132717531703187a09840) = box27686_29_gram2915_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69675984395438621762184a082a0213086b943a7967561758193a07380739753984395439143a271a451954154314031762187a084a03270213043a7a3758073765363526152a3715371527132717531703187a09840 box27686_29_gram2915_run0_eq (box27686_29_gram2915_run32_eq)

def box27686_29_gram2915 : Tree 12 := .close 44 0x98b69675984395438621762184a082a0213086b943a7967561758193a07380739753984395439143a271a451954154314031762187a084a03270213043a7a3758073765363526152a3715371527132717531703187a09840
private theorem box27686_29_gram2915_checked : box27686_29_gram2915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2913_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2915_run (by decide +kernel)

def box27686_29_gram2913 : Tree 12 := .split 32 0x804363727653637284a076538043637284a0213052734351a0515031327080735471537170515031403184a743a787a3a27375a1a471a3715371327175317031 3 7 (97735383607242) box27686_29_gram2914 box27686_29_gram2915
private theorem box27686_29_gram2913_checked : box27686_29_gram2913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2912_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2913_run box27686_29_gram2913_left_eq box27686_29_gram2913_right_eq box27686_29_gram2914_checked box27686_29_gram2915_checked

private def box27686_29_gram2916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2912_right.bind (run row27686Orientation.signs 13 0x84a0a05150318073403184a743a787a375a1a471a37153717031))).map Grid.toRows)
private def box27686_29_gram2916_run0 : Option (Grid 12) := box27686_29_gram2916_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2916_run0_eq : (box27686_29_gram2912_right.bind (run row27686Orientation.signs 13 0x84a0a05150318073403184a743a787a375a1a471a37153717031)) = box27686_29_gram2916_run0 := by decide +kernel

private theorem box27686_29_gram2916_run : box27686_29_gram2912_right.bind (run row27686Orientation.signs 13 0x84a0a05150318073403184a743a787a375a1a471a37153717031) = box27686_29_gram2916_run0 :=
  box27686_29_gram2916_run0_eq

private def box27686_29_gram2916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2916_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2916_left : Option (Grid 12) := box27686_29_gram2916_leftRows.map Grid.ofRows
private theorem box27686_29_gram2916_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2916_run0 0 0 3 7 (97735383607242) false = box27686_29_gram2916_left := by decide +kernel

private def box27686_29_gram2916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2916_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2916_right : Option (Grid 12) := box27686_29_gram2916_rightRows.map Grid.ofRows
private theorem box27686_29_gram2916_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2916_run0 0 0 3 7 (97735383607242) true = box27686_29_gram2916_right := by decide +kernel

private def box27686_29_gram2917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2916_left.bind (run row27686Orientation.signs 15 0x63727653637276536372974132709840213087a380739143a37153717031))).map Grid.toRows)
private def box27686_29_gram2917_run0 : Option (Grid 12) := box27686_29_gram2917_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2917_run0_eq : (box27686_29_gram2916_left.bind (run row27686Orientation.signs 15 0x63727653637276536372974132709840213087a380739143a37153717031)) = box27686_29_gram2917_run0 := by decide +kernel

private theorem box27686_29_gram2917_run : box27686_29_gram2916_left.bind (run row27686Orientation.signs 15 0x63727653637276536372974132709840213087a380739143a37153717031) = box27686_29_gram2917_run0 :=
  box27686_29_gram2917_run0_eq

private def box27686_29_gram2917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2917_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2917_left : Option (Grid 12) := box27686_29_gram2917_leftRows.map Grid.ofRows
private theorem box27686_29_gram2917_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2917_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2917_left := by decide +kernel

private def box27686_29_gram2917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2917_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2917_right : Option (Grid 12) := box27686_29_gram2917_rightRows.map Grid.ofRows
private theorem box27686_29_gram2917_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2917_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2917_right := by decide +kernel

private def box27686_29_gram2918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2917_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a021a086b996756175978382738073984387a19571a05197415031762184a061a584938193a65376539543914363529571537121a043a7a2735273a073807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2918_run0 : Option (Grid 12) := box27686_29_gram2918_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2918_run0_eq : (box27686_29_gram2917_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a021a086b996756175978382738073984387a19571a05197415031762184a061a584938193a65376539543914363529571537121a043a7a2735273a073807375a154a1a471a371a051)) = box27686_29_gram2918_run0 := by decide +kernel

private def box27686_29_gram2918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2918_run0.bind (run row27686Orientation.signs 11 0x98b6967598438621762184a082a021a086b996756175))).map Grid.toRows)
private def box27686_29_gram2918_run32 : Option (Grid 12) := box27686_29_gram2918_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2918_run32_eq : (box27686_29_gram2918_run0.bind (run row27686Orientation.signs 11 0x98b6967598438621762184a082a021a086b996756175)) = box27686_29_gram2918_run32 := by decide +kernel

private theorem box27686_29_gram2918_run : box27686_29_gram2917_left.bind (run row27686Orientation.signs 43 0x98b6967598438621762184a082a021a086b996756175978382738073984387a19571a05197415031762184a061a584938193a65376539543914363529571537121a043a7a2735273a073807375a154a1a471a371a051) = box27686_29_gram2918_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b6967598438621762184a082a021a086b996756175978382738073984387a19571a05197415031762184a061a584938193a65376539543914363529571537121a043a7a2735273a073807375a154a1a471a371a051 box27686_29_gram2918_run0_eq (box27686_29_gram2918_run32_eq)

def box27686_29_gram2918 : Tree 12 := .close 43 0x98b6967598438621762184a082a021a086b996756175978382738073984387a19571a05197415031762184a061a584938193a65376539543914363529571537121a043a7a2735273a073807375a154a1a471a371a051
private theorem box27686_29_gram2918_checked : box27686_29_gram2918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2917_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2918_run (by decide +kernel)

private def box27686_29_gram2919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2917_right.bind (run row27686Orientation.signs 32 0x409898b696758621762186b996756175984395719741762184a061a5819382738073a65376539543914390436352957153714031213043a732a787a35273a07375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2919_run0 : Option (Grid 12) := box27686_29_gram2919_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2919_run0_eq : (box27686_29_gram2917_right.bind (run row27686Orientation.signs 32 0x409898b696758621762186b996756175984395719741762184a061a5819382738073a65376539543914390436352957153714031213043a732a787a35273a07375a154a182a1a471a371a051)) = box27686_29_gram2919_run0 := by decide +kernel

private def box27686_29_gram2919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2919_run0.bind (run row27686Orientation.signs 6 0x409898b696758621762186b9))).map Grid.toRows)
private def box27686_29_gram2919_run32 : Option (Grid 12) := box27686_29_gram2919_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2919_run32_eq : (box27686_29_gram2919_run0.bind (run row27686Orientation.signs 6 0x409898b696758621762186b9)) = box27686_29_gram2919_run32 := by decide +kernel

private theorem box27686_29_gram2919_run : box27686_29_gram2917_right.bind (run row27686Orientation.signs 38 0x409898b696758621762186b996756175984395719741762184a061a5819382738073a65376539543914390436352957153714031213043a732a787a35273a07375a154a182a1a471a371a051) = box27686_29_gram2919_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b696758621762186b996756175984395719741762184a061a5819382738073a65376539543914390436352957153714031213043a732a787a35273a07375a154a182a1a471a371a051 box27686_29_gram2919_run0_eq (box27686_29_gram2919_run32_eq)

def box27686_29_gram2919 : Tree 12 := .close 38 0x409898b696758621762186b996756175984395719741762184a061a5819382738073a65376539543914390436352957153714031213043a732a787a35273a07375a154a182a1a471a371a051
private theorem box27686_29_gram2919_checked : box27686_29_gram2919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2917_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2919_run (by decide +kernel)

def box27686_29_gram2917 : Tree 12 := .split 15 0x63727653637276536372974132709840213087a380739143a37153717031 1 10 (124953344986881) box27686_29_gram2918 box27686_29_gram2919
private theorem box27686_29_gram2917_checked : box27686_29_gram2917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2916_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2917_run box27686_29_gram2917_left_eq box27686_29_gram2917_right_eq box27686_29_gram2918_checked box27686_29_gram2919_checked

private def box27686_29_gram2920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2916_right.bind (run row27686Orientation.signs 11 0x63727653637276536372327098402130537132717031))).map Grid.toRows)
private def box27686_29_gram2920_run0 : Option (Grid 12) := box27686_29_gram2920_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2920_run0_eq : (box27686_29_gram2916_right.bind (run row27686Orientation.signs 11 0x63727653637276536372327098402130537132717031)) = box27686_29_gram2920_run0 := by decide +kernel

private theorem box27686_29_gram2920_run : box27686_29_gram2916_right.bind (run row27686Orientation.signs 11 0x63727653637276536372327098402130537132717031) = box27686_29_gram2920_run0 :=
  box27686_29_gram2920_run0_eq

private def box27686_29_gram2920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2920_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2920_left : Option (Grid 12) := box27686_29_gram2920_leftRows.map Grid.ofRows
private theorem box27686_29_gram2920_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2920_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2920_left := by decide +kernel

private def box27686_29_gram2920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2920_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2920_right : Option (Grid 12) := box27686_29_gram2920_rightRows.map Grid.ofRows
private theorem box27686_29_gram2920_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2920_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2920_right := by decide +kernel

private def box27686_29_gram2921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2920_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a021a086b996756175819382738073984387a19571a271a05197415031762184a061a584938193a65376539143635252a1537121a043a7a2735273a073807375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2921_run0 : Option (Grid 12) := box27686_29_gram2921_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2921_run0_eq : (box27686_29_gram2920_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a021a086b996756175819382738073984387a19571a271a05197415031762184a061a584938193a65376539143635252a1537121a043a7a2735273a073807375a1a471a371a051)) = box27686_29_gram2921_run0 := by decide +kernel

private def box27686_29_gram2921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2921_run0.bind (run row27686Orientation.signs 10 0x98b6967598438621762184a082a021a086b99675))).map Grid.toRows)
private def box27686_29_gram2921_run32 : Option (Grid 12) := box27686_29_gram2921_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2921_run32_eq : (box27686_29_gram2921_run0.bind (run row27686Orientation.signs 10 0x98b6967598438621762184a082a021a086b99675)) = box27686_29_gram2921_run32 := by decide +kernel

private theorem box27686_29_gram2921_run : box27686_29_gram2920_left.bind (run row27686Orientation.signs 42 0x98b6967598438621762184a082a021a086b996756175819382738073984387a19571a271a05197415031762184a061a584938193a65376539143635252a1537121a043a7a2735273a073807375a1a471a371a051) = box27686_29_gram2921_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b6967598438621762184a082a021a086b996756175819382738073984387a19571a271a05197415031762184a061a584938193a65376539143635252a1537121a043a7a2735273a073807375a1a471a371a051 box27686_29_gram2921_run0_eq (box27686_29_gram2921_run32_eq)

def box27686_29_gram2921 : Tree 12 := .close 42 0x98b6967598438621762184a082a021a086b996756175819382738073984387a19571a271a05197415031762184a061a584938193a65376539143635252a1537121a043a7a2735273a073807375a1a471a371a051
private theorem box27686_29_gram2921_checked : box27686_29_gram2921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2920_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2921_run (by decide +kernel)

private def box27686_29_gram2922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2920_right.bind (run row27686Orientation.signs 32 0x98b68621213086b996b8967561759843957197418621762184a082a0327061a5849381938073a6539143635252a15371a2717051213043a732a787a3a2735273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2922_run0 : Option (Grid 12) := box27686_29_gram2922_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2922_run0_eq : (box27686_29_gram2920_right.bind (run row27686Orientation.signs 32 0x98b68621213086b996b8967561759843957197418621762184a082a0327061a5849381938073a6539143635252a15371a2717051213043a732a787a3a2735273a07375a1a471a371a051)) = box27686_29_gram2922_run0 := by decide +kernel

private def box27686_29_gram2922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2922_run0.bind (run row27686Orientation.signs 5 0x98b68621213086b996b8))).map Grid.toRows)
private def box27686_29_gram2922_run32 : Option (Grid 12) := box27686_29_gram2922_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2922_run32_eq : (box27686_29_gram2922_run0.bind (run row27686Orientation.signs 5 0x98b68621213086b996b8)) = box27686_29_gram2922_run32 := by decide +kernel

private theorem box27686_29_gram2922_run : box27686_29_gram2920_right.bind (run row27686Orientation.signs 37 0x98b68621213086b996b8967561759843957197418621762184a082a0327061a5849381938073a6539143635252a15371a2717051213043a732a787a3a2735273a07375a1a471a371a051) = box27686_29_gram2922_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b68621213086b996b8967561759843957197418621762184a082a0327061a5849381938073a6539143635252a15371a2717051213043a732a787a3a2735273a07375a1a471a371a051 box27686_29_gram2922_run0_eq (box27686_29_gram2922_run32_eq)

def box27686_29_gram2922 : Tree 12 := .close 37 0x98b68621213086b996b8967561759843957197418621762184a082a0327061a5849381938073a6539143635252a15371a2717051213043a732a787a3a2735273a07375a1a471a371a051
private theorem box27686_29_gram2922_checked : box27686_29_gram2922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2920_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2922_run (by decide +kernel)

def box27686_29_gram2920 : Tree 12 := .split 11 0x63727653637276536372327098402130537132717031 1 10 (124953344986881) box27686_29_gram2921 box27686_29_gram2922
private theorem box27686_29_gram2920_checked : box27686_29_gram2920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2916_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2920_run box27686_29_gram2920_left_eq box27686_29_gram2920_right_eq box27686_29_gram2921_checked box27686_29_gram2922_checked

def box27686_29_gram2916 : Tree 12 := .split 13 0x84a0a05150318073403184a743a787a375a1a471a37153717031 3 7 (97735383607242) box27686_29_gram2917 box27686_29_gram2920
private theorem box27686_29_gram2916_checked : box27686_29_gram2916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2912_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2916_run box27686_29_gram2916_left_eq box27686_29_gram2916_right_eq box27686_29_gram2917_checked box27686_29_gram2920_checked

def box27686_29_gram2912 : Tree 12 := .split 2 0x50737051 1 7 (-62419363790849) box27686_29_gram2913 box27686_29_gram2916
private theorem box27686_29_gram2912_checked : box27686_29_gram2912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2911_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2912_run box27686_29_gram2912_left_eq box27686_29_gram2912_right_eq box27686_29_gram2913_checked box27686_29_gram2916_checked

private def box27686_29_gram2923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2911_right.bind (run row27686Orientation.signs 4 0x50737051954154a1))).map Grid.toRows)
private def box27686_29_gram2923_run0 : Option (Grid 12) := box27686_29_gram2923_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2923_run0_eq : (box27686_29_gram2911_right.bind (run row27686Orientation.signs 4 0x50737051954154a1)) = box27686_29_gram2923_run0 := by decide +kernel

private theorem box27686_29_gram2923_run : box27686_29_gram2911_right.bind (run row27686Orientation.signs 4 0x50737051954154a1) = box27686_29_gram2923_run0 :=
  box27686_29_gram2923_run0_eq

private def box27686_29_gram2923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2923_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2923_left : Option (Grid 12) := box27686_29_gram2923_leftRows.map Grid.ofRows
private theorem box27686_29_gram2923_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2923_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2923_left := by decide +kernel

private def box27686_29_gram2923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2923_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2923_right : Option (Grid 12) := box27686_29_gram2923_rightRows.map Grid.ofRows
private theorem box27686_29_gram2923_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2923_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2923_right := by decide +kernel

private def box27686_29_gram2924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2923_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152a271a4515431403184a0213043a784935273a3514351a0515031403198a03270a94043a754715371a0517051a273a0738073507375a1a471a371327175317031))).map Grid.toRows)
private def box27686_29_gram2924_run0 : Option (Grid 12) := box27686_29_gram2924_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2924_run0_eq : (box27686_29_gram2923_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152a271a4515431403184a0213043a784935273a3514351a0515031403198a03270a94043a754715371a0517051a273a0738073507375a1a471a371327175317031)) = box27686_29_gram2924_run0 := by decide +kernel

private def box27686_29_gram2924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2924_run0.bind (run row27686Orientation.signs 15 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152))).map Grid.toRows)
private def box27686_29_gram2924_run32 : Option (Grid 12) := box27686_29_gram2924_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2924_run32_eq : (box27686_29_gram2924_run0.bind (run row27686Orientation.signs 15 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152)) = box27686_29_gram2924_run32 := by decide +kernel

private theorem box27686_29_gram2924_run : box27686_29_gram2923_left.bind (run row27686Orientation.signs 47 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152a271a4515431403184a0213043a784935273a3514351a0515031403198a03270a94043a754715371a0517051a273a0738073507375a1a471a371327175317031) = box27686_29_gram2924_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152a271a4515431403184a0213043a784935273a3514351a0515031403198a03270a94043a754715371a0517051a273a0738073507375a1a471a371327175317031 box27686_29_gram2924_run0_eq (box27686_29_gram2924_run32_eq)

private def box27686_29_gram2924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2924_run32 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2924_left : Option (Grid 12) := box27686_29_gram2924_leftRows.map Grid.ofRows
private theorem box27686_29_gram2924_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2924_run32 0 0 3 7 (97735383607242) false = box27686_29_gram2924_left := by decide +kernel

private def box27686_29_gram2924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2924_run32 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2924_right : Option (Grid 12) := box27686_29_gram2924_rightRows.map Grid.ofRows
private theorem box27686_29_gram2924_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2924_run32 0 0 3 7 (97735383607242) true = box27686_29_gram2924_right := by decide +kernel

private def box27686_29_gram2925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2924_left.bind (run row27686Orientation.signs 32 0x98b69843967197418621762184a082a0213086b996b843a798b661a5967581938073984395439143a6719571a2718261a451a351543140318621762198a084a082a03270a9409740213086b943a761a587a3a273a0738073a6719671a3715371703176213270))).map Grid.toRows)
private def box27686_29_gram2925_run0 : Option (Grid 12) := box27686_29_gram2925_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2925_run0_eq : (box27686_29_gram2924_left.bind (run row27686Orientation.signs 32 0x98b69843967197418621762184a082a0213086b996b843a798b661a5967581938073984395439143a6719571a2718261a451a351543140318621762198a084a082a03270a9409740213086b943a761a587a3a273a0738073a6719671a3715371703176213270)) = box27686_29_gram2925_run0 := by decide +kernel

private def box27686_29_gram2925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2925_run0.bind (run row27686Orientation.signs 19 0x98b69843967197418621762184a082a0213086b996b843a798b661a596758193807398439543))).map Grid.toRows)
private def box27686_29_gram2925_run32 : Option (Grid 12) := box27686_29_gram2925_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2925_run32_eq : (box27686_29_gram2925_run0.bind (run row27686Orientation.signs 19 0x98b69843967197418621762184a082a0213086b996b843a798b661a596758193807398439543)) = box27686_29_gram2925_run32 := by decide +kernel

private theorem box27686_29_gram2925_run : box27686_29_gram2924_left.bind (run row27686Orientation.signs 51 0x98b69843967197418621762184a082a0213086b996b843a798b661a5967581938073984395439143a6719571a2718261a451a351543140318621762198a084a082a03270a9409740213086b943a761a587a3a273a0738073a6719671a3715371703176213270) = box27686_29_gram2925_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b69843967197418621762184a082a0213086b996b843a798b661a5967581938073984395439143a6719571a2718261a451a351543140318621762198a084a082a03270a9409740213086b943a761a587a3a273a0738073a6719671a3715371703176213270 box27686_29_gram2925_run0_eq (box27686_29_gram2925_run32_eq)

def box27686_29_gram2925 : Tree 12 := .close 51 0x98b69843967197418621762184a082a0213086b996b843a798b661a5967581938073984395439143a6719571a2718261a451a351543140318621762198a084a082a03270a9409740213086b943a761a587a3a273a0738073a6719671a3715371703176213270
private theorem box27686_29_gram2925_checked : box27686_29_gram2925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2924_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2925_run (by decide +kernel)

private def box27686_29_gram2926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2924_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_29_gram2926_run0 : Option (Grid 12) := box27686_29_gram2926_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2926_run0_eq : (box27686_29_gram2924_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_29_gram2926_run0 := by decide +kernel

private theorem box27686_29_gram2926_run : box27686_29_gram2924_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_29_gram2926_run0 :=
  box27686_29_gram2926_run0_eq

def box27686_29_gram2926 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_29_gram2926_checked : box27686_29_gram2926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2924_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2926_run (by decide +kernel)

def box27686_29_gram2924 : Tree 12 := .split 47 0x61a5a671762161a5a671762161a5a62161a581939741a621984091436152a271a4515431403184a0213043a784935273a3514351a0515031403198a03270a94043a754715371a0517051a273a0738073507375a1a471a371327175317031 3 7 (97735383607242) box27686_29_gram2925 box27686_29_gram2926
private theorem box27686_29_gram2924_checked : box27686_29_gram2924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2923_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2924_run box27686_29_gram2924_left_eq box27686_29_gram2924_right_eq box27686_29_gram2925_checked box27686_29_gram2926_checked

private def box27686_29_gram2927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2923_right.bind (run row27686Orientation.signs 13 0x765363723270547153717051503132a775a1a471a37153717031))).map Grid.toRows)
private def box27686_29_gram2927_run0 : Option (Grid 12) := box27686_29_gram2927_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2927_run0_eq : (box27686_29_gram2923_right.bind (run row27686Orientation.signs 13 0x765363723270547153717051503132a775a1a471a37153717031)) = box27686_29_gram2927_run0 := by decide +kernel

private theorem box27686_29_gram2927_run : box27686_29_gram2923_right.bind (run row27686Orientation.signs 13 0x765363723270547153717051503132a775a1a471a37153717031) = box27686_29_gram2927_run0 :=
  box27686_29_gram2927_run0_eq

private def box27686_29_gram2927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2927_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2927_left : Option (Grid 12) := box27686_29_gram2927_leftRows.map Grid.ofRows
private theorem box27686_29_gram2927_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2927_run0 0 0 3 7 (97735383607242) false = box27686_29_gram2927_left := by decide +kernel

private def box27686_29_gram2927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2927_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2927_right : Option (Grid 12) := box27686_29_gram2927_rightRows.map Grid.ofRows
private theorem box27686_29_gram2927_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2927_run0 0 0 3 7 (97735383607242) true = box27686_29_gram2927_right := by decide +kernel

private def box27686_29_gram2928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2927_left.bind (run row27686Orientation.signs 32 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621617581937621984061a576a29571a62184a02130a273827380739753954391436152a05140313270213084a743a732a787a35273a073a371537170313270))).map Grid.toRows)
private def box27686_29_gram2928_run0 : Option (Grid 12) := box27686_29_gram2928_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2928_run0_eq : (box27686_29_gram2927_left.bind (run row27686Orientation.signs 32 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621617581937621984061a576a29571a62184a02130a273827380739753954391436152a05140313270213084a743a732a787a35273a073a371537170313270)) = box27686_29_gram2928_run0 := by decide +kernel

private def box27686_29_gram2928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2928_run0.bind (run row27686Orientation.signs 24 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671))).map Grid.toRows)
private def box27686_29_gram2928_run32 : Option (Grid 12) := box27686_29_gram2928_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2928_run32_eq : (box27686_29_gram2928_run0.bind (run row27686Orientation.signs 24 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671)) = box27686_29_gram2928_run32 := by decide +kernel

private theorem box27686_29_gram2928_run : box27686_29_gram2927_left.bind (run row27686Orientation.signs 56 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621617581937621984061a576a29571a62184a02130a273827380739753954391436152a05140313270213084a743a732a787a35273a073a371537170313270) = box27686_29_gram2928_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621617581937621984061a576a29571a62184a02130a273827380739753954391436152a05140313270213084a743a732a787a35273a073a371537170313270 box27686_29_gram2928_run0_eq (box27686_29_gram2928_run32_eq)

def box27686_29_gram2928 : Tree 12 := .close 56 0x218682a38193a273a382826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621617581937621984061a576a29571a62184a02130a273827380739753954391436152a05140313270213084a743a732a787a35273a073a371537170313270
private theorem box27686_29_gram2928_checked : box27686_29_gram2928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2927_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2928_run (by decide +kernel)

private def box27686_29_gram2929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2927_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671762182a0984061759571a271762184a02130807397537653954391436352615252a1a051503140313270213084a743a782a732a787a3a27352736372a37153717031))).map Grid.toRows)
private def box27686_29_gram2929_run0 : Option (Grid 12) := box27686_29_gram2929_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2929_run0_eq : (box27686_29_gram2927_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671762182a0984061759571a271762184a02130807397537653954391436352615252a1a051503140313270213084a743a782a732a787a3a27352736372a37153717031)) = box27686_29_gram2929_run0 := by decide +kernel

private def box27686_29_gram2929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2929_run0.bind (run row27686Orientation.signs 22 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621))).map Grid.toRows)
private def box27686_29_gram2929_run32 : Option (Grid 12) := box27686_29_gram2929_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2929_run32_eq : (box27686_29_gram2929_run0.bind (run row27686Orientation.signs 22 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a6717621)) = box27686_29_gram2929_run32 := by decide +kernel

private theorem box27686_29_gram2929_run : box27686_29_gram2927_right.bind (run row27686Orientation.signs 54 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671762182a0984061759571a271762184a02130807397537653954391436352615252a1a051503140313270213084a743a782a732a787a3a27352736372a37153717031) = box27686_29_gram2929_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671762182a0984061759571a271762184a02130807397537653954391436352615252a1a051503140313270213084a743a782a732a787a3a27352736372a37153717031 box27686_29_gram2929_run0_eq (box27686_29_gram2929_run32_eq)

def box27686_29_gram2929 : Tree 12 := .close 54 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b961a59675a671762182a0984061759571a271762184a02130807397537653954391436352615252a1a051503140313270213084a743a782a732a787a3a27352736372a37153717031
private theorem box27686_29_gram2929_checked : box27686_29_gram2929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2927_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2929_run (by decide +kernel)

def box27686_29_gram2927 : Tree 12 := .split 13 0x765363723270547153717051503132a775a1a471a37153717031 3 7 (97735383607242) box27686_29_gram2928 box27686_29_gram2929
private theorem box27686_29_gram2927_checked : box27686_29_gram2927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2923_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2927_run box27686_29_gram2927_left_eq box27686_29_gram2927_right_eq box27686_29_gram2928_checked box27686_29_gram2929_checked

def box27686_29_gram2923 : Tree 12 := .split 4 0x50737051954154a1 1 7 (-62419363790849) box27686_29_gram2924 box27686_29_gram2927
private theorem box27686_29_gram2923_checked : box27686_29_gram2923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2911_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2923_run box27686_29_gram2923_left_eq box27686_29_gram2923_right_eq box27686_29_gram2924_checked box27686_29_gram2927_checked

def box27686_29_gram2911 : Tree 12 := .split 0 0x0 1 10 (130578416770589) box27686_29_gram2912 box27686_29_gram2923
private theorem box27686_29_gram2911_checked : box27686_29_gram2911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2910_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2911_run box27686_29_gram2911_left_eq box27686_29_gram2911_right_eq box27686_29_gram2912_checked box27686_29_gram2923_checked

private def box27686_29_gram2930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2910_right.bind (run row27686Orientation.signs 7 0xa2735073a3713271873175317031))).map Grid.toRows)
private def box27686_29_gram2930_run0 : Option (Grid 12) := box27686_29_gram2930_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2930_run0_eq : (box27686_29_gram2910_right.bind (run row27686Orientation.signs 7 0xa2735073a3713271873175317031)) = box27686_29_gram2930_run0 := by decide +kernel

private theorem box27686_29_gram2930_run : box27686_29_gram2910_right.bind (run row27686Orientation.signs 7 0xa2735073a3713271873175317031) = box27686_29_gram2930_run0 :=
  box27686_29_gram2930_run0_eq

private def box27686_29_gram2930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2930_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2930_left : Option (Grid 12) := box27686_29_gram2930_leftRows.map Grid.ofRows
private theorem box27686_29_gram2930_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2930_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2930_left := by decide +kernel

private def box27686_29_gram2930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2930_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2930_right : Option (Grid 12) := box27686_29_gram2930_rightRows.map Grid.ofRows
private theorem box27686_29_gram2930_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2930_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2930_right := by decide +kernel

private def box27686_29_gram2931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2930_left.bind (run row27686Orientation.signs 7 0x4051543184a743a754a1a471a051))).map Grid.toRows)
private def box27686_29_gram2931_run0 : Option (Grid 12) := box27686_29_gram2931_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2931_run0_eq : (box27686_29_gram2930_left.bind (run row27686Orientation.signs 7 0x4051543184a743a754a1a471a051)) = box27686_29_gram2931_run0 := by decide +kernel

private theorem box27686_29_gram2931_run : box27686_29_gram2930_left.bind (run row27686Orientation.signs 7 0x4051543184a743a754a1a471a051) = box27686_29_gram2931_run0 :=
  box27686_29_gram2931_run0_eq

private def box27686_29_gram2931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2931_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2931_left : Option (Grid 12) := box27686_29_gram2931_leftRows.map Grid.ofRows
private theorem box27686_29_gram2931_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2931_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2931_left := by decide +kernel

private def box27686_29_gram2931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2931_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2931_right : Option (Grid 12) := box27686_29_gram2931_rightRows.map Grid.ofRows
private theorem box27686_29_gram2931_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2931_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2931_right := by decide +kernel

private def box27686_29_gram2932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2931_left.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_29_gram2932_run0 : Option (Grid 12) := box27686_29_gram2932_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2932_run0_eq : (box27686_29_gram2931_left.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_29_gram2932_run0 := by decide +kernel

private theorem box27686_29_gram2932_run : box27686_29_gram2931_left.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_29_gram2932_run0 :=
  box27686_29_gram2932_run0_eq

def box27686_29_gram2932 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_29_gram2932_checked : box27686_29_gram2932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2931_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2932_run (by decide +kernel)

private def box27686_29_gram2933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2931_right.bind (run row27686Orientation.signs 32 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493914390438043615252a1a2715271403198a084a0213080434351a0519541503184a032708043547153717051403184a0a94043a7a073807375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2933_run0 : Option (Grid 12) := box27686_29_gram2933_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2933_run0_eq : (box27686_29_gram2931_right.bind (run row27686Orientation.signs 32 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493914390438043615252a1a2715271403198a084a0213080434351a0519541503184a032708043547153717051403184a0a94043a7a073807375a1a471a3717031)) = box27686_29_gram2933_run0 := by decide +kernel

private def box27686_29_gram2933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2933_run0.bind (run row27686Orientation.signs 32 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493))).map Grid.toRows)
private def box27686_29_gram2933_run32 : Option (Grid 12) := box27686_29_gram2933_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2933_run32_eq : (box27686_29_gram2933_run0.bind (run row27686Orientation.signs 32 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493)) = box27686_29_gram2933_run32 := by decide +kernel

private def box27686_29_gram2933_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2933_run32.bind (run row27686Orientation.signs 8 0x409898b6804380a29671826186217621))).map Grid.toRows)
private def box27686_29_gram2933_run64 : Option (Grid 12) := box27686_29_gram2933_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2933_run64_eq : (box27686_29_gram2933_run32.bind (run row27686Orientation.signs 8 0x409898b6804380a29671826186217621)) = box27686_29_gram2933_run64 := by decide +kernel

private theorem box27686_29_gram2933_run : box27686_29_gram2931_right.bind (run row27686Orientation.signs 72 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493914390438043615252a1a2715271403198a084a0213080434351a0519541503184a032708043547153717051403184a0a94043a7a073807375a1a471a3717031) = box27686_29_gram2933_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493914390438043615252a1a2715271403198a084a0213080434351a0519541503184a032708043547153717051403184a0a94043a7a073807375a1a471a3717031 box27686_29_gram2933_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493 box27686_29_gram2933_run32_eq (box27686_29_gram2933_run64_eq))

def box27686_29_gram2933 : Tree 12 := .close 72 0x409898b6804380a2967182618621762186b996b89675617598438621762184a082a086b99675617598438043762184a061a5765380439571a62184a0632061a597538043a621602184a0984095408493914390438043615252a1a2715271403198a084a0213080434351a0519541503184a032708043547153717051403184a0a94043a7a073807375a1a471a3717031
private theorem box27686_29_gram2933_checked : box27686_29_gram2933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2931_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2933_run (by decide +kernel)

def box27686_29_gram2931 : Tree 12 := .split 7 0x4051543184a743a754a1a471a051 1 7 (-62419363790849) box27686_29_gram2932 box27686_29_gram2933
private theorem box27686_29_gram2931_checked : box27686_29_gram2931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2930_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2931_run box27686_29_gram2931_left_eq box27686_29_gram2931_right_eq box27686_29_gram2932_checked box27686_29_gram2933_checked

private def box27686_29_gram2934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2930_right.bind (run row27686Orientation.signs 10 0x6021213032102130321021303210213061a575a1))).map Grid.toRows)
private def box27686_29_gram2934_run0 : Option (Grid 12) := box27686_29_gram2934_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2934_run0_eq : (box27686_29_gram2930_right.bind (run row27686Orientation.signs 10 0x6021213032102130321021303210213061a575a1)) = box27686_29_gram2934_run0 := by decide +kernel

private theorem box27686_29_gram2934_run : box27686_29_gram2930_right.bind (run row27686Orientation.signs 10 0x6021213032102130321021303210213061a575a1) = box27686_29_gram2934_run0 :=
  box27686_29_gram2934_run0_eq

private def box27686_29_gram2934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2934_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2934_left : Option (Grid 12) := box27686_29_gram2934_leftRows.map Grid.ofRows
private theorem box27686_29_gram2934_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2934_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2934_left := by decide +kernel

private def box27686_29_gram2934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2934_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2934_right : Option (Grid 12) := box27686_29_gram2934_rightRows.map Grid.ofRows
private theorem box27686_29_gram2934_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2934_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2934_right := by decide +kernel

private def box27686_29_gram2935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2934_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_29_gram2935_run0 : Option (Grid 12) := box27686_29_gram2935_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2935_run0_eq : (box27686_29_gram2934_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_29_gram2935_run0 := by decide +kernel

private theorem box27686_29_gram2935_run : box27686_29_gram2934_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_29_gram2935_run0 :=
  box27686_29_gram2935_run0_eq

def box27686_29_gram2935 : Tree 12 := .close 2 0xa1757531
private theorem box27686_29_gram2935_checked : box27686_29_gram2935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2934_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2935_run (by decide +kernel)

private def box27686_29_gram2936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2934_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a391439571a3514351a0515031403176213270213076539143635261525471537152714351705132702130632032a78073607275a154a1a471a3714371705197317031))).map Grid.toRows)
private def box27686_29_gram2936_run0 : Option (Grid 12) := box27686_29_gram2936_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2936_run0_eq : (box27686_29_gram2934_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a391439571a3514351a0515031403176213270213076539143635261525471537152714351705132702130632032a78073607275a154a1a471a3714371705197317031)) = box27686_29_gram2936_run0 := by decide +kernel

private def box27686_29_gram2936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2936_run0.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143))).map Grid.toRows)
private def box27686_29_gram2936_run32 : Option (Grid 12) := box27686_29_gram2936_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2936_run32_eq : (box27686_29_gram2936_run0.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143)) = box27686_29_gram2936_run32 := by decide +kernel

private def box27686_29_gram2936_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2936_run32.bind (run row27686Orientation.signs 26 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a2718621))).map Grid.toRows)
private def box27686_29_gram2936_run64 : Option (Grid 12) := box27686_29_gram2936_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2936_run64_eq : (box27686_29_gram2936_run32.bind (run row27686Orientation.signs 26 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a2718621)) = box27686_29_gram2936_run64 := by decide +kernel

private theorem box27686_29_gram2936_run : box27686_29_gram2934_right.bind (run row27686Orientation.signs 90 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a391439571a3514351a0515031403176213270213076539143635261525471537152714351705132702130632032a78073607275a154a1a471a3714371705197317031) = box27686_29_gram2936_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a391439571a3514351a0515031403176213270213076539143635261525471537152714351705132702130632032a78073607275a154a1a471a3714371705197317031 box27686_29_gram2936_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143 box27686_29_gram2936_run32_eq (box27686_29_gram2936_run64_eq))

def box27686_29_gram2936 : Tree 12 := .close 90 0x1083807387a281a280a270a2a08281328261213086b996b898b681939671862182a032a086b996b898b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a391439571a3514351a0515031403176213270213076539143635261525471537152714351705132702130632032a78073607275a154a1a471a3714371705197317031
private theorem box27686_29_gram2936_checked : box27686_29_gram2936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2934_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2936_run (by decide +kernel)

def box27686_29_gram2934 : Tree 12 := .split 10 0x6021213032102130321021303210213061a575a1 1 7 (-62419363790849) box27686_29_gram2935 box27686_29_gram2936
private theorem box27686_29_gram2934_checked : box27686_29_gram2934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2930_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2934_run box27686_29_gram2934_left_eq box27686_29_gram2934_right_eq box27686_29_gram2935_checked box27686_29_gram2936_checked

def box27686_29_gram2930 : Tree 12 := .split 7 0xa2735073a3713271873175317031 1 10 (130578416770589) box27686_29_gram2931 box27686_29_gram2934
private theorem box27686_29_gram2930_checked : box27686_29_gram2930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2910_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2930_run box27686_29_gram2930_left_eq box27686_29_gram2930_right_eq box27686_29_gram2931_checked box27686_29_gram2934_checked

def box27686_29_gram2910 : Tree 12 := .split 2 0x75a13271 3 7 (103608754035414) box27686_29_gram2911 box27686_29_gram2930
theorem box27686_29_gram2910_checked : box27686_29_gram2910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2909_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2910_run box27686_29_gram2910_left_eq box27686_29_gram2910_right_eq box27686_29_gram2911_checked box27686_29_gram2930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
