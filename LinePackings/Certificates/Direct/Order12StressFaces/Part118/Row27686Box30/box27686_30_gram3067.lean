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
private theorem box27686_30_gram3067_run : box27686_30_gram3066_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3066_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3066_left

private def box27686_30_gram3067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3066_left 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram3067_left : Option (Grid 12) := box27686_30_gram3067_leftRows.map Grid.ofRows
private theorem box27686_30_gram3067_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3066_left 0 0 1 10 (130922616308685) false = box27686_30_gram3067_left := by decide +kernel

private def box27686_30_gram3067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3066_left 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram3067_right : Option (Grid 12) := box27686_30_gram3067_rightRows.map Grid.ofRows
private theorem box27686_30_gram3067_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3066_left 0 0 1 10 (130922616308685) true = box27686_30_gram3067_right := by decide +kernel

private def box27686_30_gram3068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3067_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1))).map Grid.toRows)
private def box27686_30_gram3068_run0 : Option (Grid 12) := box27686_30_gram3068_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3068_run0_eq : (box27686_30_gram3067_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1)) = box27686_30_gram3068_run0 := by decide +kernel

private theorem box27686_30_gram3068_run : box27686_30_gram3067_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1) = box27686_30_gram3068_run0 :=
  box27686_30_gram3068_run0_eq

private def box27686_30_gram3068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3068_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3068_left : Option (Grid 12) := box27686_30_gram3068_leftRows.map Grid.ofRows
private theorem box27686_30_gram3068_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3068_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3068_left := by decide +kernel

private def box27686_30_gram3068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3068_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3068_right : Option (Grid 12) := box27686_30_gram3068_rightRows.map Grid.ofRows
private theorem box27686_30_gram3068_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3068_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3068_right := by decide +kernel

private def box27686_30_gram3069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3068_left.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a0632080436021615252a1a271403184a09840213084934351a0515031403184a03270547153717051983084a743a787a3a273a0738073507375a1a471a371327175317031))).map Grid.toRows)
private def box27686_30_gram3069_run0 : Option (Grid 12) := box27686_30_gram3069_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3069_run0_eq : (box27686_30_gram3068_left.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a0632080436021615252a1a271403184a09840213084934351a0515031403184a03270547153717051983084a743a787a3a273a0738073507375a1a471a371327175317031)) = box27686_30_gram3069_run0 := by decide +kernel

private def box27686_30_gram3069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3069_run0.bind (run row27686Orientation.signs 17 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a063208043))).map Grid.toRows)
private def box27686_30_gram3069_run32 : Option (Grid 12) := box27686_30_gram3069_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3069_run32_eq : (box27686_30_gram3069_run0.bind (run row27686Orientation.signs 17 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a063208043)) = box27686_30_gram3069_run32 := by decide +kernel

private theorem box27686_30_gram3069_run : box27686_30_gram3068_left.bind (run row27686Orientation.signs 49 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a0632080436021615252a1a271403184a09840213084934351a0515031403184a03270547153717051983084a743a787a3a273a0738073507375a1a471a371327175317031) = box27686_30_gram3069_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a0632080436021615252a1a271403184a09840213084934351a0515031403184a03270547153717051983084a743a787a3a273a0738073507375a1a471a371327175317031 box27686_30_gram3069_run0_eq (box27686_30_gram3069_run32_eq)

private def box27686_30_gram3069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3069_run32 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3069_left : Option (Grid 12) := box27686_30_gram3069_leftRows.map Grid.ofRows
private theorem box27686_30_gram3069_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3069_run32 0 0 3 7 (98063949202180) false = box27686_30_gram3069_left := by decide +kernel

private def box27686_30_gram3069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3069_run32 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3069_right : Option (Grid 12) := box27686_30_gram3069_rightRows.map Grid.ofRows
private theorem box27686_30_gram3069_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3069_run32 0 0 3 7 (98063949202180) true = box27686_30_gram3069_right := by decide +kernel

private def box27686_30_gram3070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3069_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a0974021308193807376539843954391436352615295715431403184a032709740213043a787a384935273a073975391438043a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram3070_run0 : Option (Grid 12) := box27686_30_gram3070_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3070_run0_eq : (box27686_30_gram3069_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a0974021308193807376539843954391436352615295715431403184a032709740213043a787a384935273a073975391438043a3715371437170313270)) = box27686_30_gram3070_run0 := by decide +kernel

private def box27686_30_gram3070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3070_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967598438621762184a082a086b996756175807398439571a2717621))).map Grid.toRows)
private def box27686_30_gram3070_run32 : Option (Grid 12) := box27686_30_gram3070_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3070_run32_eq : (box27686_30_gram3070_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967598438621762184a082a086b996756175807398439571a2717621)) = box27686_30_gram3070_run32 := by decide +kernel

private theorem box27686_30_gram3070_run : box27686_30_gram3069_left.bind (run row27686Orientation.signs 49 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a0974021308193807376539843954391436352615295715431403184a032709740213043a787a384935273a073975391438043a3715371437170313270) = box27686_30_gram3070_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a0974021308193807376539843954391436352615295715431403184a032709740213043a787a384935273a073975391438043a3715371437170313270 box27686_30_gram3070_run0_eq (box27686_30_gram3070_run32_eq)

def box27686_30_gram3070 : Tree 12 := .close 49 0x86b996b898b6967598438621762184a082a086b996756175807398439571a271762187a084a0974021308193807376539843954391436352615295715431403184a032709740213043a787a384935273a073975391438043a3715371437170313270
private theorem box27686_30_gram3070_checked : box27686_30_gram3070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3069_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3070_run (by decide +kernel)

private def box27686_30_gram3071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3069_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175819380739753984395439143a271954154318621762187a084a082a0213043a761758493a073807361527632a37163715371527132717531703187a0))).map Grid.toRows)
private def box27686_30_gram3071_run0 : Option (Grid 12) := box27686_30_gram3071_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3071_run0_eq : (box27686_30_gram3069_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175819380739753984395439143a271954154318621762187a084a082a0213043a761758493a073807361527632a37163715371527132717531703187a0)) = box27686_30_gram3071_run0 := by decide +kernel

private def box27686_30_gram3071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3071_run0.bind (run row27686Orientation.signs 4 0x862182a086b996b8))).map Grid.toRows)
private def box27686_30_gram3071_run32 : Option (Grid 12) := box27686_30_gram3071_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3071_run32_eq : (box27686_30_gram3071_run0.bind (run row27686Orientation.signs 4 0x862182a086b996b8)) = box27686_30_gram3071_run32 := by decide +kernel

private theorem box27686_30_gram3071_run : box27686_30_gram3069_right.bind (run row27686Orientation.signs 36 0x862182a086b996b896756175819380739753984395439143a271954154318621762187a084a082a0213043a761758493a073807361527632a37163715371527132717531703187a0) = box27686_30_gram3071_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862182a086b996b896756175819380739753984395439143a271954154318621762187a084a082a0213043a761758493a073807361527632a37163715371527132717531703187a0 box27686_30_gram3071_run0_eq (box27686_30_gram3071_run32_eq)

def box27686_30_gram3071 : Tree 12 := .close 36 0x862182a086b996b896756175819380739753984395439143a271954154318621762187a084a082a0213043a761758493a073807361527632a37163715371527132717531703187a0
private theorem box27686_30_gram3071_checked : box27686_30_gram3071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3069_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3071_run (by decide +kernel)

def box27686_30_gram3069 : Tree 12 := .split 49 0x804384a0804384a0804384a0804384a0804384a0804384a07653804384a0632080436021615252a1a271403184a09840213084934351a0515031403184a03270547153717051983084a743a787a3a273a0738073507375a1a471a371327175317031 3 7 (98063949202180) box27686_30_gram3070 box27686_30_gram3071
private theorem box27686_30_gram3069_checked : box27686_30_gram3069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3068_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3069_run box27686_30_gram3069_left_eq box27686_30_gram3069_right_eq box27686_30_gram3070_checked box27686_30_gram3071_checked

private def box27686_30_gram3072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3068_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371))).map Grid.toRows)
private def box27686_30_gram3072_run0 : Option (Grid 12) := box27686_30_gram3072_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3072_run0_eq : (box27686_30_gram3068_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371)) = box27686_30_gram3072_run0 := by decide +kernel

private theorem box27686_30_gram3072_run : box27686_30_gram3068_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371) = box27686_30_gram3072_run0 :=
  box27686_30_gram3072_run0_eq

private def box27686_30_gram3072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3072_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3072_left : Option (Grid 12) := box27686_30_gram3072_leftRows.map Grid.ofRows
private theorem box27686_30_gram3072_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3072_run0 0 0 3 7 (98063949202180) false = box27686_30_gram3072_left := by decide +kernel

private def box27686_30_gram3072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3072_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3072_right : Option (Grid 12) := box27686_30_gram3072_rightRows.map Grid.ofRows
private theorem box27686_30_gram3072_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3072_run0 0 0 3 7 (98063949202180) true = box27686_30_gram3072_right := by decide +kernel

private def box27686_30_gram3073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3072_left.bind (run row27686Orientation.signs 20 0x6372765363727653973198a0a940217380739143637250314031327087a3a073a371537143717031))).map Grid.toRows)
private def box27686_30_gram3073_run0 : Option (Grid 12) := box27686_30_gram3073_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3073_run0_eq : (box27686_30_gram3072_left.bind (run row27686Orientation.signs 20 0x6372765363727653973198a0a940217380739143637250314031327087a3a073a371537143717031)) = box27686_30_gram3073_run0 := by decide +kernel

private theorem box27686_30_gram3073_run : box27686_30_gram3072_left.bind (run row27686Orientation.signs 20 0x6372765363727653973198a0a940217380739143637250314031327087a3a073a371537143717031) = box27686_30_gram3073_run0 :=
  box27686_30_gram3073_run0_eq

private def box27686_30_gram3073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3073_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram3073_left : Option (Grid 12) := box27686_30_gram3073_leftRows.map Grid.ofRows
private theorem box27686_30_gram3073_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3073_run0 0 0 1 10 (125308936066736) false = box27686_30_gram3073_left := by decide +kernel

private def box27686_30_gram3073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3073_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram3073_right : Option (Grid 12) := box27686_30_gram3073_rightRows.map Grid.ofRows
private theorem box27686_30_gram3073_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3073_run0 0 0 1 10 (125308936066736) true = box27686_30_gram3073_right := by decide +kernel

private def box27686_30_gram3074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3073_left.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b18398438621762184a082a021a086b9b39896756175978382738073984387a19571a05197415031762184a061a5849381938073a653765395439143635295715371403121a043a787a3a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram3074_run0 : Option (Grid 12) := box27686_30_gram3074_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3074_run0_eq : (box27686_30_gram3073_left.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b18398438621762184a082a021a086b9b39896756175978382738073984387a19571a05197415031762184a061a5849381938073a653765395439143635295715371403121a043a787a3a2735273a07375a154a1a471a371a051)) = box27686_30_gram3074_run0 := by decide +kernel

private def box27686_30_gram3074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3074_run0.bind (run row27686Orientation.signs 18 0x61b8b19898b696756175b18398438621762184a082a021a086b9b3989675617597838273))).map Grid.toRows)
private def box27686_30_gram3074_run32 : Option (Grid 12) := box27686_30_gram3074_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3074_run32_eq : (box27686_30_gram3074_run0.bind (run row27686Orientation.signs 18 0x61b8b19898b696756175b18398438621762184a082a021a086b9b3989675617597838273)) = box27686_30_gram3074_run32 := by decide +kernel

private theorem box27686_30_gram3074_run : box27686_30_gram3073_left.bind (run row27686Orientation.signs 50 0x61b8b19898b696756175b18398438621762184a082a021a086b9b39896756175978382738073984387a19571a05197415031762184a061a5849381938073a653765395439143635295715371403121a043a787a3a2735273a07375a154a1a471a371a051) = box27686_30_gram3074_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61b8b19898b696756175b18398438621762184a082a021a086b9b39896756175978382738073984387a19571a05197415031762184a061a5849381938073a653765395439143635295715371403121a043a787a3a2735273a07375a154a1a471a371a051 box27686_30_gram3074_run0_eq (box27686_30_gram3074_run32_eq)

def box27686_30_gram3074 : Tree 12 := .close 50 0x61b8b19898b696756175b18398438621762184a082a021a086b9b39896756175978382738073984387a19571a05197415031762184a061a5849381938073a653765395439143635295715371403121a043a787a3a2735273a07375a154a1a471a371a051
private theorem box27686_30_gram3074_checked : box27686_30_gram3074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3073_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3074_run (by decide +kernel)

private def box27686_30_gram3075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3073_right.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram3075_run0 : Option (Grid 12) := box27686_30_gram3075_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3075_run0_eq : (box27686_30_gram3073_right.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a182a1a471a371)) = box27686_30_gram3075_run0 := by decide +kernel

private def box27686_30_gram3075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3075_run0.bind (run row27686Orientation.signs 7 0x96b898b6967598438621762184a0))).map Grid.toRows)
private def box27686_30_gram3075_run32 : Option (Grid 12) := box27686_30_gram3075_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3075_run32_eq : (box27686_30_gram3075_run0.bind (run row27686Orientation.signs 7 0x96b898b6967598438621762184a0)) = box27686_30_gram3075_run32 := by decide +kernel

private theorem box27686_30_gram3075_run : box27686_30_gram3073_right.bind (run row27686Orientation.signs 39 0x96b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a182a1a471a371) = box27686_30_gram3075_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a182a1a471a371 box27686_30_gram3075_run0_eq (box27686_30_gram3075_run32_eq)

def box27686_30_gram3075 : Tree 12 := .close 39 0x96b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a182a1a471a371
private theorem box27686_30_gram3075_checked : box27686_30_gram3075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3073_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3075_run (by decide +kernel)

def box27686_30_gram3073 : Tree 12 := .split 20 0x6372765363727653973198a0a940217380739143637250314031327087a3a073a371537143717031 1 10 (125308936066736) box27686_30_gram3074 box27686_30_gram3075
private theorem box27686_30_gram3073_checked : box27686_30_gram3073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3072_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3073_run box27686_30_gram3073_left_eq box27686_30_gram3073_right_eq box27686_30_gram3074_checked box27686_30_gram3075_checked

private def box27686_30_gram3076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3072_right.bind (run row27686Orientation.signs 20 0x63727653637276532130849391436372503198a03270a94043a7a0738073a3715371327197317031))).map Grid.toRows)
private def box27686_30_gram3076_run0 : Option (Grid 12) := box27686_30_gram3076_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3076_run0_eq : (box27686_30_gram3072_right.bind (run row27686Orientation.signs 20 0x63727653637276532130849391436372503198a03270a94043a7a0738073a3715371327197317031)) = box27686_30_gram3076_run0 := by decide +kernel

private theorem box27686_30_gram3076_run : box27686_30_gram3072_right.bind (run row27686Orientation.signs 20 0x63727653637276532130849391436372503198a03270a94043a7a0738073a3715371327197317031) = box27686_30_gram3076_run0 :=
  box27686_30_gram3076_run0_eq

private def box27686_30_gram3076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3076_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram3076_left : Option (Grid 12) := box27686_30_gram3076_leftRows.map Grid.ofRows
private theorem box27686_30_gram3076_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3076_run0 0 0 1 10 (125308936066736) false = box27686_30_gram3076_left := by decide +kernel

private def box27686_30_gram3076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3076_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram3076_right : Option (Grid 12) := box27686_30_gram3076_rightRows.map Grid.ofRows
private theorem box27686_30_gram3076_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3076_run0 0 0 1 10 (125308936066736) true = box27686_30_gram3076_right := by decide +kernel

private def box27686_30_gram3077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3076_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0213086b99675617582739843804387a195719741762184a0327061a581938073a65376539843954391436352957153717051403184a043a787a35273a07375a154a152a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram3077_run0 : Option (Grid 12) := box27686_30_gram3077_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3077_run0_eq : (box27686_30_gram3076_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0213086b99675617582739843804387a195719741762184a0327061a581938073a65376539843954391436352957153717051403184a043a787a35273a07375a154a152a1a471a371a051)) = box27686_30_gram3077_run0 := by decide +kernel

private def box27686_30_gram3077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3077_run0.bind (run row27686Orientation.signs 12 0x98b6967598438621762184a082a0213086b9967561758273))).map Grid.toRows)
private def box27686_30_gram3077_run32 : Option (Grid 12) := box27686_30_gram3077_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3077_run32_eq : (box27686_30_gram3077_run0.bind (run row27686Orientation.signs 12 0x98b6967598438621762184a082a0213086b9967561758273)) = box27686_30_gram3077_run32 := by decide +kernel

private theorem box27686_30_gram3077_run : box27686_30_gram3076_left.bind (run row27686Orientation.signs 44 0x98b6967598438621762184a082a0213086b99675617582739843804387a195719741762184a0327061a581938073a65376539843954391436352957153717051403184a043a787a35273a07375a154a152a1a471a371a051) = box27686_30_gram3077_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967598438621762184a082a0213086b99675617582739843804387a195719741762184a0327061a581938073a65376539843954391436352957153717051403184a043a787a35273a07375a154a152a1a471a371a051 box27686_30_gram3077_run0_eq (box27686_30_gram3077_run32_eq)

def box27686_30_gram3077 : Tree 12 := .close 44 0x98b6967598438621762184a082a0213086b99675617582739843804387a195719741762184a0327061a581938073a65376539843954391436352957153717051403184a043a787a35273a07375a154a152a1a471a371a051
private theorem box27686_30_gram3077_checked : box27686_30_gram3077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3076_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3077_run (by decide +kernel)

private def box27686_30_gram3078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3076_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0213086b99675617582739843a0515031762184a0327061a5819380739753a65395439143635252a195715371705154314031213043a732a787a3527375a154a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram3078_run0 : Option (Grid 12) := box27686_30_gram3078_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3078_run0_eq : (box27686_30_gram3076_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0213086b99675617582739843a0515031762184a0327061a5819380739753a65395439143635252a195715371705154314031213043a732a787a3527375a154a1a471a371a051)) = box27686_30_gram3078_run0 := by decide +kernel

private def box27686_30_gram3078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3078_run0.bind (run row27686Orientation.signs 10 0x98b6967598438621762184a082a0213086b99675))).map Grid.toRows)
private def box27686_30_gram3078_run32 : Option (Grid 12) := box27686_30_gram3078_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3078_run32_eq : (box27686_30_gram3078_run0.bind (run row27686Orientation.signs 10 0x98b6967598438621762184a082a0213086b99675)) = box27686_30_gram3078_run32 := by decide +kernel

private theorem box27686_30_gram3078_run : box27686_30_gram3076_right.bind (run row27686Orientation.signs 42 0x98b6967598438621762184a082a0213086b99675617582739843a0515031762184a0327061a5819380739753a65395439143635252a195715371705154314031213043a732a787a3527375a154a1a471a371a051) = box27686_30_gram3078_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b6967598438621762184a082a0213086b99675617582739843a0515031762184a0327061a5819380739753a65395439143635252a195715371705154314031213043a732a787a3527375a154a1a471a371a051 box27686_30_gram3078_run0_eq (box27686_30_gram3078_run32_eq)

def box27686_30_gram3078 : Tree 12 := .close 42 0x98b6967598438621762184a082a0213086b99675617582739843a0515031762184a0327061a5819380739753a65395439143635252a195715371705154314031213043a732a787a3527375a154a1a471a371a051
private theorem box27686_30_gram3078_checked : box27686_30_gram3078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3076_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3078_run (by decide +kernel)

def box27686_30_gram3076 : Tree 12 := .split 20 0x63727653637276532130849391436372503198a03270a94043a7a0738073a3715371327197317031 1 10 (125308936066736) box27686_30_gram3077 box27686_30_gram3078
private theorem box27686_30_gram3076_checked : box27686_30_gram3076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3072_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3076_run box27686_30_gram3076_left_eq box27686_30_gram3076_right_eq box27686_30_gram3077_checked box27686_30_gram3078_checked

def box27686_30_gram3072 : Tree 12 := .split 4 0x87a375a1a471a371 3 7 (98063949202180) box27686_30_gram3073 box27686_30_gram3076
private theorem box27686_30_gram3072_checked : box27686_30_gram3072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3068_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3072_run box27686_30_gram3072_left_eq box27686_30_gram3072_right_eq box27686_30_gram3073_checked box27686_30_gram3076_checked

def box27686_30_gram3068 : Tree 12 := .split 4 0xa0515073705175a1 1 7 (-62734214503372) box27686_30_gram3069 box27686_30_gram3072
private theorem box27686_30_gram3068_checked : box27686_30_gram3068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3067_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3068_run box27686_30_gram3068_left_eq box27686_30_gram3068_right_eq box27686_30_gram3069_checked box27686_30_gram3072_checked

private def box27686_30_gram3079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3067_right.bind (run row27686Orientation.signs 4 0x50737051954154a1))).map Grid.toRows)
private def box27686_30_gram3079_run0 : Option (Grid 12) := box27686_30_gram3079_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3079_run0_eq : (box27686_30_gram3067_right.bind (run row27686Orientation.signs 4 0x50737051954154a1)) = box27686_30_gram3079_run0 := by decide +kernel

private theorem box27686_30_gram3079_run : box27686_30_gram3067_right.bind (run row27686Orientation.signs 4 0x50737051954154a1) = box27686_30_gram3079_run0 :=
  box27686_30_gram3079_run0_eq

private def box27686_30_gram3079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3079_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3079_left : Option (Grid 12) := box27686_30_gram3079_leftRows.map Grid.ofRows
private theorem box27686_30_gram3079_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3079_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3079_left := by decide +kernel

private def box27686_30_gram3079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3079_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3079_right : Option (Grid 12) := box27686_30_gram3079_rightRows.map Grid.ofRows
private theorem box27686_30_gram3079_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3079_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3079_right := by decide +kernel

private def box27686_30_gram3080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3079_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a45197415431403184a0213043a7849352739143a3514351a0515031403198a03270a94054715371a051705143a7a273a0738073507375a1a471a371327175317031))).map Grid.toRows)
private def box27686_30_gram3080_run0 : Option (Grid 12) := box27686_30_gram3080_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3080_run0_eq : (box27686_30_gram3079_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a45197415431403184a0213043a7849352739143a3514351a0515031403198a03270a94054715371a051705143a7a273a0738073507375a1a471a371327175317031)) = box27686_30_gram3080_run0 := by decide +kernel

private def box27686_30_gram3080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3080_run0.bind (run row27686Orientation.signs 20 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a451))).map Grid.toRows)
private def box27686_30_gram3080_run32 : Option (Grid 12) := box27686_30_gram3080_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3080_run32_eq : (box27686_30_gram3080_run0.bind (run row27686Orientation.signs 20 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a451)) = box27686_30_gram3080_run32 := by decide +kernel

private theorem box27686_30_gram3080_run : box27686_30_gram3079_left.bind (run row27686Orientation.signs 52 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a45197415431403184a0213043a7849352739143a3514351a0515031403198a03270a94054715371a051705143a7a273a0738073507375a1a471a371327175317031) = box27686_30_gram3080_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a45197415431403184a0213043a7849352739143a3514351a0515031403198a03270a94054715371a051705143a7a273a0738073507375a1a471a371327175317031 box27686_30_gram3080_run0_eq (box27686_30_gram3080_run32_eq)

private def box27686_30_gram3080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3080_run32 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3080_left : Option (Grid 12) := box27686_30_gram3080_leftRows.map Grid.ofRows
private theorem box27686_30_gram3080_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3080_run32 0 0 3 7 (98063949202180) false = box27686_30_gram3080_left := by decide +kernel

private def box27686_30_gram3080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3080_run32 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3080_right : Option (Grid 12) := box27686_30_gram3080_rightRows.map Grid.ofRows
private theorem box27686_30_gram3080_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3080_run32 0 0 3 7 (98063949202180) true = box27686_30_gram3080_right := by decide +kernel

private def box27686_30_gram3081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3080_left.bind (run row27686Orientation.signs 32 0x96b898b69843967197418621762184a082a0213086b996b898b661a5967581938073984395439143a6719571a2718621762198a087a084a082a03270a9409740213086b943a761a5a0738073a67196715371703176213270))).map Grid.toRows)
private def box27686_30_gram3081_run0 : Option (Grid 12) := box27686_30_gram3081_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3081_run0_eq : (box27686_30_gram3080_left.bind (run row27686Orientation.signs 32 0x96b898b69843967197418621762184a082a0213086b996b898b661a5967581938073984395439143a6719571a2718621762198a087a084a082a03270a9409740213086b943a761a5a0738073a67196715371703176213270)) = box27686_30_gram3081_run0 := by decide +kernel

private def box27686_30_gram3081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3081_run0.bind (run row27686Orientation.signs 12 0x96b898b69843967197418621762184a082a0213086b996b8))).map Grid.toRows)
private def box27686_30_gram3081_run32 : Option (Grid 12) := box27686_30_gram3081_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3081_run32_eq : (box27686_30_gram3081_run0.bind (run row27686Orientation.signs 12 0x96b898b69843967197418621762184a082a0213086b996b8)) = box27686_30_gram3081_run32 := by decide +kernel

private theorem box27686_30_gram3081_run : box27686_30_gram3080_left.bind (run row27686Orientation.signs 44 0x96b898b69843967197418621762184a082a0213086b996b898b661a5967581938073984395439143a6719571a2718621762198a087a084a082a03270a9409740213086b943a761a5a0738073a67196715371703176213270) = box27686_30_gram3081_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b898b69843967197418621762184a082a0213086b996b898b661a5967581938073984395439143a6719571a2718621762198a087a084a082a03270a9409740213086b943a761a5a0738073a67196715371703176213270 box27686_30_gram3081_run0_eq (box27686_30_gram3081_run32_eq)

def box27686_30_gram3081 : Tree 12 := .close 44 0x96b898b69843967197418621762184a082a0213086b996b898b661a5967581938073984395439143a6719571a2718621762198a087a084a082a03270a9409740213086b943a761a5a0738073a67196715371703176213270
private theorem box27686_30_gram3081_checked : box27686_30_gram3081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3080_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3081_run (by decide +kernel)

private def box27686_30_gram3082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3080_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_30_gram3082_run0 : Option (Grid 12) := box27686_30_gram3082_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3082_run0_eq : (box27686_30_gram3080_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_30_gram3082_run0 := by decide +kernel

private theorem box27686_30_gram3082_run : box27686_30_gram3080_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_30_gram3082_run0 :=
  box27686_30_gram3082_run0_eq

def box27686_30_gram3082 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_30_gram3082_checked : box27686_30_gram3082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3080_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3082_run (by decide +kernel)

def box27686_30_gram3080 : Tree 12 := .split 52 0x61a5a671762161a5a671762161a5a671762161a5a62161a584938193a621984091436152a271a45197415431403184a0213043a7849352739143a3514351a0515031403198a03270a94054715371a051705143a7a273a0738073507375a1a471a371327175317031 3 7 (98063949202180) box27686_30_gram3081 box27686_30_gram3082
private theorem box27686_30_gram3080_checked : box27686_30_gram3080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3079_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3080_run box27686_30_gram3080_left_eq box27686_30_gram3080_right_eq box27686_30_gram3081_checked box27686_30_gram3082_checked

private def box27686_30_gram3083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3079_right.bind (run row27686Orientation.signs 11 0x765363723270547153717051503175a1a47153717031))).map Grid.toRows)
private def box27686_30_gram3083_run0 : Option (Grid 12) := box27686_30_gram3083_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3083_run0_eq : (box27686_30_gram3079_right.bind (run row27686Orientation.signs 11 0x765363723270547153717051503175a1a47153717031)) = box27686_30_gram3083_run0 := by decide +kernel

private theorem box27686_30_gram3083_run : box27686_30_gram3079_right.bind (run row27686Orientation.signs 11 0x765363723270547153717051503175a1a47153717031) = box27686_30_gram3083_run0 :=
  box27686_30_gram3083_run0_eq

private def box27686_30_gram3083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3083_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3083_left : Option (Grid 12) := box27686_30_gram3083_leftRows.map Grid.ofRows
private theorem box27686_30_gram3083_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3083_run0 0 0 3 7 (98063949202180) false = box27686_30_gram3083_left := by decide +kernel

private def box27686_30_gram3083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3083_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3083_right : Option (Grid 12) := box27686_30_gram3083_rightRows.map Grid.ofRows
private theorem box27686_30_gram3083_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3083_run0 0 0 3 7 (98063949202180) true = box27686_30_gram3083_right := by decide +kernel

private def box27686_30_gram3084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3083_left.bind (run row27686Orientation.signs 32 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5a671967176216175762161757621984076536352615284a021308273527380739753954391436372a051543150314031327084a743a732a787a3a37153717031))).map Grid.toRows)
private def box27686_30_gram3084_run0 : Option (Grid 12) := box27686_30_gram3084_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3084_run0_eq : (box27686_30_gram3083_left.bind (run row27686Orientation.signs 32 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5a671967176216175762161757621984076536352615284a021308273527380739753954391436372a051543150314031327084a743a732a787a3a37153717031)) = box27686_30_gram3084_run0 := by decide +kernel

private def box27686_30_gram3084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3084_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5))).map Grid.toRows)
private def box27686_30_gram3084_run32 : Option (Grid 12) := box27686_30_gram3084_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3084_run32_eq : (box27686_30_gram3084_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5)) = box27686_30_gram3084_run32 := by decide +kernel

private def box27686_30_gram3084_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3084_run32.bind (run row27686Orientation.signs 9 0x86b996b898b6862186b998b6819396718621))).map Grid.toRows)
private def box27686_30_gram3084_run64 : Option (Grid 12) := box27686_30_gram3084_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3084_run64_eq : (box27686_30_gram3084_run32.bind (run row27686Orientation.signs 9 0x86b996b898b6862186b998b6819396718621)) = box27686_30_gram3084_run64 := by decide +kernel

private theorem box27686_30_gram3084_run : box27686_30_gram3083_left.bind (run row27686Orientation.signs 73 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5a671967176216175762161757621984076536352615284a021308273527380739753954391436372a051543150314031327084a743a732a787a3a37153717031) = box27686_30_gram3084_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5a671967176216175762161757621984076536352615284a021308273527380739753954391436372a051543150314031327084a743a732a787a3a37153717031 box27686_30_gram3084_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5 box27686_30_gram3084_run32_eq (box27686_30_gram3084_run64_eq))

private def box27686_30_gram3084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3084_run64 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram3084_left : Option (Grid 12) := box27686_30_gram3084_leftRows.map Grid.ofRows
private theorem box27686_30_gram3084_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3084_run64 0 0 1 10 (136536296550634) false = box27686_30_gram3084_left := by decide +kernel

private def box27686_30_gram3084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3084_run64 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram3084_right : Option (Grid 12) := box27686_30_gram3084_rightRows.map Grid.ofRows
private theorem box27686_30_gram3084_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3084_run64 0 0 1 10 (136536296550634) true = box27686_30_gram3084_right := by decide +kernel

private def box27686_30_gram3085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3084_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696756375978397539843954386719571537154317621984086b996b884a743a798b661a587a38493819375a154a1a671a471a371))).map Grid.toRows)
private def box27686_30_gram3085_run0 : Option (Grid 12) := box27686_30_gram3085_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3085_run0_eq : (box27686_30_gram3084_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696756375978397539843954386719571537154317621984086b996b884a743a798b661a587a38493819375a154a1a671a471a371)) = box27686_30_gram3085_run0 := by decide +kernel

private theorem box27686_30_gram3085_run : box27686_30_gram3084_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696756375978397539843954386719571537154317621984086b996b884a743a798b661a587a38493819375a154a1a671a471a371) = box27686_30_gram3085_run0 :=
  box27686_30_gram3085_run0_eq

def box27686_30_gram3085 : Tree 12 := .close 30 0x63b996b8b39898b696756375978397539843954386719571537154317621984086b996b884a743a798b661a587a38493819375a154a1a671a471a371
private theorem box27686_30_gram3085_checked : box27686_30_gram3085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3084_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3085_run (by decide +kernel)

private def box27686_30_gram3086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3084_right.bind (run row27686Orientation.signs 32 0x108381a280728132826186b996b898b661a5967581938273975395439143a67195715371a27170515431862176219840213086b996b884a743a732a798b661a587a38193a27380739753954387a175a154a1a671a471a371))).map Grid.toRows)
private def box27686_30_gram3086_run0 : Option (Grid 12) := box27686_30_gram3086_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3086_run0_eq : (box27686_30_gram3084_right.bind (run row27686Orientation.signs 32 0x108381a280728132826186b996b898b661a5967581938273975395439143a67195715371a27170515431862176219840213086b996b884a743a732a798b661a587a38193a27380739753954387a175a154a1a671a471a371)) = box27686_30_gram3086_run0 := by decide +kernel

private def box27686_30_gram3086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3086_run0.bind (run row27686Orientation.signs 12 0x108381a280728132826186b996b898b661a5967581938273))).map Grid.toRows)
private def box27686_30_gram3086_run32 : Option (Grid 12) := box27686_30_gram3086_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3086_run32_eq : (box27686_30_gram3086_run0.bind (run row27686Orientation.signs 12 0x108381a280728132826186b996b898b661a5967581938273)) = box27686_30_gram3086_run32 := by decide +kernel

private theorem box27686_30_gram3086_run : box27686_30_gram3084_right.bind (run row27686Orientation.signs 44 0x108381a280728132826186b996b898b661a5967581938273975395439143a67195715371a27170515431862176219840213086b996b884a743a732a798b661a587a38193a27380739753954387a175a154a1a671a471a371) = box27686_30_gram3086_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x108381a280728132826186b996b898b661a5967581938273975395439143a67195715371a27170515431862176219840213086b996b884a743a732a798b661a587a38193a27380739753954387a175a154a1a671a471a371 box27686_30_gram3086_run0_eq (box27686_30_gram3086_run32_eq)

def box27686_30_gram3086 : Tree 12 := .close 44 0x108381a280728132826186b996b898b661a5967581938273975395439143a67195715371a27170515431862176219840213086b996b884a743a732a798b661a587a38193a27380739753954387a175a154a1a671a471a371
private theorem box27686_30_gram3086_checked : box27686_30_gram3086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3084_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3086_run (by decide +kernel)

def box27686_30_gram3084 : Tree 12 := .split 73 0x86b996b898b6862186b998b681939671862186b998b661a58193a67196718621762186b998b661a5a671967182618621762186b998b661a5a671967182618621762186b961a5a67196718261762186b961a5a671967176216175762161757621984076536352615284a021308273527380739753954391436372a051543150314031327084a743a732a787a3a37153717031 1 10 (136536296550634) box27686_30_gram3085 box27686_30_gram3086
private theorem box27686_30_gram3084_checked : box27686_30_gram3084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3083_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3084_run box27686_30_gram3084_left_eq box27686_30_gram3084_right_eq box27686_30_gram3085_checked box27686_30_gram3086_checked

private def box27686_30_gram3087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3083_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0984061759753a271762184a09540213082738073765391436352615252a1a051503140313270213084a743a732a787a3a27352736372a3715371437132717031))).map Grid.toRows)
private def box27686_30_gram3087_run0 : Option (Grid 12) := box27686_30_gram3087_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3087_run0_eq : (box27686_30_gram3083_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0984061759753a271762184a09540213082738073765391436352615252a1a051503140313270213084a743a732a787a3a27352736372a3715371437132717031)) = box27686_30_gram3087_run0 := by decide +kernel

private def box27686_30_gram3087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3087_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0))).map Grid.toRows)
private def box27686_30_gram3087_run32 : Option (Grid 12) := box27686_30_gram3087_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3087_run32_eq : (box27686_30_gram3087_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0)) = box27686_30_gram3087_run32 := by decide +kernel

private def box27686_30_gram3087_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3087_run32.bind (run row27686Orientation.signs 19 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b68621))).map Grid.toRows)
private def box27686_30_gram3087_run64 : Option (Grid 12) := box27686_30_gram3087_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3087_run64_eq : (box27686_30_gram3087_run32.bind (run row27686Orientation.signs 19 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b68621)) = box27686_30_gram3087_run64 := by decide +kernel

private theorem box27686_30_gram3087_run : box27686_30_gram3083_right.bind (run row27686Orientation.signs 83 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0984061759753a271762184a09540213082738073765391436352615252a1a051503140313270213084a743a732a787a3a27352736372a3715371437132717031) = box27686_30_gram3087_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0984061759753a271762184a09540213082738073765391436352615252a1a051503140313270213084a743a732a787a3a27352736372a3715371437132717031 box27686_30_gram3087_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0 box27686_30_gram3087_run32_eq (box27686_30_gram3087_run64_eq))

def box27686_30_gram3087 : Tree 12 := .close 83 0x409884a798b687a3908380a2a382967187618261862186b996b898b6819386b996b898b6862186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b998b661a5a671967182618621762186b961a5a6719671762161a5a671762182a0984061759753a271762184a09540213082738073765391436352615252a1a051503140313270213084a743a732a787a3a27352736372a3715371437132717031
private theorem box27686_30_gram3087_checked : box27686_30_gram3087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3083_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3087_run (by decide +kernel)

def box27686_30_gram3083 : Tree 12 := .split 11 0x765363723270547153717051503175a1a47153717031 3 7 (98063949202180) box27686_30_gram3084 box27686_30_gram3087
private theorem box27686_30_gram3083_checked : box27686_30_gram3083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3079_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3083_run box27686_30_gram3083_left_eq box27686_30_gram3083_right_eq box27686_30_gram3084_checked box27686_30_gram3087_checked

def box27686_30_gram3079 : Tree 12 := .split 4 0x50737051954154a1 1 7 (-62734214503372) box27686_30_gram3080 box27686_30_gram3083
private theorem box27686_30_gram3079_checked : box27686_30_gram3079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3067_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3079_run box27686_30_gram3079_left_eq box27686_30_gram3079_right_eq box27686_30_gram3080_checked box27686_30_gram3083_checked

def box27686_30_gram3067 : Tree 12 := .split 0 0x0 1 10 (130922616308685) box27686_30_gram3068 box27686_30_gram3079
theorem box27686_30_gram3067_checked : box27686_30_gram3067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3066_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3067_run box27686_30_gram3067_left_eq box27686_30_gram3067_right_eq box27686_30_gram3068_checked box27686_30_gram3079_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
