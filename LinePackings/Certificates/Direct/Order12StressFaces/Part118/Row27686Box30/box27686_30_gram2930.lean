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
private theorem box27686_30_gram2930_run : box27686_30_gram2929_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2929_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2929_left

private def box27686_30_gram2930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2929_left 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2930_left : Option (Grid 12) := box27686_30_gram2930_leftRows.map Grid.ofRows
private theorem box27686_30_gram2930_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2929_left 0 0 1 7 (-62734214503372) false = box27686_30_gram2930_left := by decide +kernel

private def box27686_30_gram2930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2929_left 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2930_right : Option (Grid 12) := box27686_30_gram2930_rightRows.map Grid.ofRows
private theorem box27686_30_gram2930_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2929_left 0 0 1 7 (-62734214503372) true = box27686_30_gram2930_right := by decide +kernel

private def box27686_30_gram2931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2930_left.bind (run row27686Orientation.signs 13 0x4031984084a743a787a38073507375a1a471a371637132717031))).map Grid.toRows)
private def box27686_30_gram2931_run0 : Option (Grid 12) := box27686_30_gram2931_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2931_run0_eq : (box27686_30_gram2930_left.bind (run row27686Orientation.signs 13 0x4031984084a743a787a38073507375a1a471a371637132717031)) = box27686_30_gram2931_run0 := by decide +kernel

private theorem box27686_30_gram2931_run : box27686_30_gram2930_left.bind (run row27686Orientation.signs 13 0x4031984084a743a787a38073507375a1a471a371637132717031) = box27686_30_gram2931_run0 :=
  box27686_30_gram2931_run0_eq

private def box27686_30_gram2931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2931_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2931_left : Option (Grid 12) := box27686_30_gram2931_leftRows.map Grid.ofRows
private theorem box27686_30_gram2931_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2931_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2931_left := by decide +kernel

private def box27686_30_gram2931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2931_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2931_right : Option (Grid 12) := box27686_30_gram2931_rightRows.map Grid.ofRows
private theorem box27686_30_gram2931_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2931_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2931_right := by decide +kernel

private def box27686_30_gram2932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2931_left.bind (run row27686Orientation.signs 17 0x63728493819391433270984043a784932173807376536372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2932_run0 : Option (Grid 12) := box27686_30_gram2932_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2932_run0_eq : (box27686_30_gram2931_left.bind (run row27686Orientation.signs 17 0x63728493819391433270984043a784932173807376536372a3715371437170313270)) = box27686_30_gram2932_run0 := by decide +kernel

private theorem box27686_30_gram2932_run : box27686_30_gram2931_left.bind (run row27686Orientation.signs 17 0x63728493819391433270984043a784932173807376536372a3715371437170313270) = box27686_30_gram2932_run0 :=
  box27686_30_gram2932_run0_eq

private def box27686_30_gram2932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2932_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2932_left : Option (Grid 12) := box27686_30_gram2932_leftRows.map Grid.ofRows
private theorem box27686_30_gram2932_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2932_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2932_left := by decide +kernel

private def box27686_30_gram2932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2932_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2932_right : Option (Grid 12) := box27686_30_gram2932_rightRows.map Grid.ofRows
private theorem box27686_30_gram2932_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2932_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2932_right := by decide +kernel

private def box27686_30_gram2933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2932_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073763287a1a051503186219840974061a584938193a65376539843914363525371403184a082a021a043a79783a27382735273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2933_run0 : Option (Grid 12) := box27686_30_gram2933_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2933_run0_eq : (box27686_30_gram2932_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073763287a1a051503186219840974061a584938193a65376539843914363525371403184a082a021a043a79783a27382735273a073807387a175a1a471a371a051)) = box27686_30_gram2933_run0 := by decide +kernel

private def box27686_30_gram2933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2933_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073))).map Grid.toRows)
private def box27686_30_gram2933_run32 : Option (Grid 12) := box27686_30_gram2933_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2933_run32_eq : (box27686_30_gram2933_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073)) = box27686_30_gram2933_run32 := by decide +kernel

private theorem box27686_30_gram2933_run : box27686_30_gram2932_left.bind (run row27686Orientation.signs 49 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073763287a1a051503186219840974061a584938193a65376539843914363525371403184a082a021a043a79783a27382735273a073807387a175a1a471a371a051) = box27686_30_gram2933_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073763287a1a051503186219840974061a584938193a65376539843914363525371403184a082a021a043a79783a27382735273a073807387a175a1a471a371a051 box27686_30_gram2933_run0_eq (box27686_30_gram2933_run32_eq)

def box27686_30_gram2933 : Tree 12 := .close 49 0x86b996b898b69675967195718621762182a021a0984096b861759174978382738073763287a1a051503186219840974061a584938193a65376539843914363525371403184a082a021a043a79783a27382735273a073807387a175a1a471a371a051
private theorem box27686_30_gram2933_checked : box27686_30_gram2933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2932_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2933_run (by decide +kernel)

private def box27686_30_gram2934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2932_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a021a086b99675617596a397838273807387a19571a05150317621a940974061a581939783a653765398439143904363525371403184a021a043a7a675a2735273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2934_run0 : Option (Grid 12) := box27686_30_gram2934_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2934_run0_eq : (box27686_30_gram2932_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a021a086b99675617596a397838273807387a19571a05150317621a940974061a581939783a653765398439143904363525371403184a021a043a7a675a2735273a07375a1a471a371a051)) = box27686_30_gram2934_run0 := by decide +kernel

private def box27686_30_gram2934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2934_run0.bind (run row27686Orientation.signs 11 0x98b6967598438621762184a021a086b99675617596a3))).map Grid.toRows)
private def box27686_30_gram2934_run32 : Option (Grid 12) := box27686_30_gram2934_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2934_run32_eq : (box27686_30_gram2934_run0.bind (run row27686Orientation.signs 11 0x98b6967598438621762184a021a086b99675617596a3)) = box27686_30_gram2934_run32 := by decide +kernel

private theorem box27686_30_gram2934_run : box27686_30_gram2932_right.bind (run row27686Orientation.signs 43 0x98b6967598438621762184a021a086b99675617596a397838273807387a19571a05150317621a940974061a581939783a653765398439143904363525371403184a021a043a7a675a2735273a07375a1a471a371a051) = box27686_30_gram2934_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b6967598438621762184a021a086b99675617596a397838273807387a19571a05150317621a940974061a581939783a653765398439143904363525371403184a021a043a7a675a2735273a07375a1a471a371a051 box27686_30_gram2934_run0_eq (box27686_30_gram2934_run32_eq)

def box27686_30_gram2934 : Tree 12 := .close 43 0x98b6967598438621762184a021a086b99675617596a397838273807387a19571a05150317621a940974061a581939783a653765398439143904363525371403184a021a043a7a675a2735273a07375a1a471a371a051
private theorem box27686_30_gram2934_checked : box27686_30_gram2934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2932_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2934_run (by decide +kernel)

def box27686_30_gram2932 : Tree 12 := .split 17 0x63728493819391433270984043a784932173807376536372a3715371437170313270 1 10 (125308936066736) box27686_30_gram2933 box27686_30_gram2934
private theorem box27686_30_gram2932_checked : box27686_30_gram2932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2931_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2932_run box27686_30_gram2932_left_eq box27686_30_gram2932_right_eq box27686_30_gram2933_checked box27686_30_gram2934_checked

private def box27686_30_gram2935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2931_right.bind (run row27686Orientation.signs 24 0x6372765384a098408493819380739143637284a032709840213043a787a38493a07380739753a3715371437132717031))).map Grid.toRows)
private def box27686_30_gram2935_run0 : Option (Grid 12) := box27686_30_gram2935_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2935_run0_eq : (box27686_30_gram2931_right.bind (run row27686Orientation.signs 24 0x6372765384a098408493819380739143637284a032709840213043a787a38493a07380739753a3715371437132717031)) = box27686_30_gram2935_run0 := by decide +kernel

private theorem box27686_30_gram2935_run : box27686_30_gram2931_right.bind (run row27686Orientation.signs 24 0x6372765384a098408493819380739143637284a032709840213043a787a38493a07380739753a3715371437132717031) = box27686_30_gram2935_run0 :=
  box27686_30_gram2935_run0_eq

private def box27686_30_gram2935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2935_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2935_left : Option (Grid 12) := box27686_30_gram2935_leftRows.map Grid.ofRows
private theorem box27686_30_gram2935_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2935_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2935_left := by decide +kernel

private def box27686_30_gram2935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2935_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2935_right : Option (Grid 12) := box27686_30_gram2935_rightRows.map Grid.ofRows
private theorem box27686_30_gram2935_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2935_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2935_right := by decide +kernel

private def box27686_30_gram2936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2935_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a03270974061a584938193a6537653984395439143904363529571537170515431403184a082a021a043a79783a27382735273a0738073984387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2936_run0 : Option (Grid 12) := box27686_30_gram2936_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2936_run0_eq : (box27686_30_gram2935_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a03270974061a584938193a6537653984395439143904363529571537170515431403184a082a021a043a79783a27382735273a0738073984387a175a154a1a471a371a051)) = box27686_30_gram2936_run0 := by decide +kernel

private def box27686_30_gram2936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2936_run0.bind (run row27686Orientation.signs 23 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a032709740))).map Grid.toRows)
private def box27686_30_gram2936_run32 : Option (Grid 12) := box27686_30_gram2936_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2936_run32_eq : (box27686_30_gram2936_run0.bind (run row27686Orientation.signs 23 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a032709740)) = box27686_30_gram2936_run32 := by decide +kernel

private theorem box27686_30_gram2936_run : box27686_30_gram2935_left.bind (run row27686Orientation.signs 55 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a03270974061a584938193a6537653984395439143904363529571537170515431403184a082a021a043a79783a27382735273a0738073984387a175a154a1a471a371a051) = box27686_30_gram2936_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a03270974061a584938193a6537653984395439143904363529571537170515431403184a082a021a043a79783a27382735273a0738073984387a175a154a1a471a371a051 box27686_30_gram2936_run0_eq (box27686_30_gram2936_run32_eq)

def box27686_30_gram2936 : Tree 12 := .close 55 0x409898b696758621762184a082a021a0984096b861759783a2738273807387a1a05150318621762184a03270974061a584938193a6537653984395439143904363529571537170515431403184a082a021a043a79783a27382735273a0738073984387a175a154a1a471a371a051
private theorem box27686_30_gram2936_checked : box27686_30_gram2936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2935_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2936_run (by decide +kernel)

private def box27686_30_gram2937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2935_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762184a082a021a086b9967561758073984387a19571a0515031762184a0974061a58193a6537653914363525371403121a043a7a273527375a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2937_run0 : Option (Grid 12) := box27686_30_gram2937_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2937_run0_eq : (box27686_30_gram2935_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762184a082a021a086b9967561758073984387a19571a0515031762184a0974061a58193a6537653914363525371403121a043a7a273527375a1a471a371a051)) = box27686_30_gram2937_run0 := by decide +kernel

private def box27686_30_gram2937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2937_run0.bind (run row27686Orientation.signs 5 0x98b69675978398438621))).map Grid.toRows)
private def box27686_30_gram2937_run32 : Option (Grid 12) := box27686_30_gram2937_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2937_run32_eq : (box27686_30_gram2937_run0.bind (run row27686Orientation.signs 5 0x98b69675978398438621)) = box27686_30_gram2937_run32 := by decide +kernel

private theorem box27686_30_gram2937_run : box27686_30_gram2935_right.bind (run row27686Orientation.signs 37 0x98b69675978398438621762184a082a021a086b9967561758073984387a19571a0515031762184a0974061a58193a6537653914363525371403121a043a7a273527375a1a471a371a051) = box27686_30_gram2937_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69675978398438621762184a082a021a086b9967561758073984387a19571a0515031762184a0974061a58193a6537653914363525371403121a043a7a273527375a1a471a371a051 box27686_30_gram2937_run0_eq (box27686_30_gram2937_run32_eq)

def box27686_30_gram2937 : Tree 12 := .close 37 0x98b69675978398438621762184a082a021a086b9967561758073984387a19571a0515031762184a0974061a58193a6537653914363525371403121a043a7a273527375a1a471a371a051
private theorem box27686_30_gram2937_checked : box27686_30_gram2937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2935_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2937_run (by decide +kernel)

def box27686_30_gram2935 : Tree 12 := .split 24 0x6372765384a098408493819380739143637284a032709840213043a787a38493a07380739753a3715371437132717031 1 10 (125308936066736) box27686_30_gram2936 box27686_30_gram2937
private theorem box27686_30_gram2935_checked : box27686_30_gram2935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2931_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2935_run box27686_30_gram2935_left_eq box27686_30_gram2935_right_eq box27686_30_gram2936_checked box27686_30_gram2937_checked

def box27686_30_gram2931 : Tree 12 := .split 13 0x4031984084a743a787a38073507375a1a471a371637132717031 3 7 (86332350202833) box27686_30_gram2932 box27686_30_gram2935
private theorem box27686_30_gram2931_checked : box27686_30_gram2931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2930_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2931_run box27686_30_gram2931_left_eq box27686_30_gram2931_right_eq box27686_30_gram2932_checked box27686_30_gram2935_checked

private def box27686_30_gram2938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2930_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031))).map Grid.toRows)
private def box27686_30_gram2938_run0 : Option (Grid 12) := box27686_30_gram2938_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2938_run0_eq : (box27686_30_gram2930_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031)) = box27686_30_gram2938_run0 := by decide +kernel

private theorem box27686_30_gram2938_run : box27686_30_gram2930_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031) = box27686_30_gram2938_run0 :=
  box27686_30_gram2938_run0_eq

private def box27686_30_gram2938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2938_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2938_left : Option (Grid 12) := box27686_30_gram2938_leftRows.map Grid.ofRows
private theorem box27686_30_gram2938_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2938_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2938_left := by decide +kernel

private def box27686_30_gram2938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2938_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2938_right : Option (Grid 12) := box27686_30_gram2938_rightRows.map Grid.ofRows
private theorem box27686_30_gram2938_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2938_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2938_right := by decide +kernel

private def box27686_30_gram2939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2938_left.bind (run row27686Orientation.signs 17 0x84a02173807363724031327084a743a787a3a07376536372a072a371537170313270))).map Grid.toRows)
private def box27686_30_gram2939_run0 : Option (Grid 12) := box27686_30_gram2939_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2939_run0_eq : (box27686_30_gram2938_left.bind (run row27686Orientation.signs 17 0x84a02173807363724031327084a743a787a3a07376536372a072a371537170313270)) = box27686_30_gram2939_run0 := by decide +kernel

private theorem box27686_30_gram2939_run : box27686_30_gram2938_left.bind (run row27686Orientation.signs 17 0x84a02173807363724031327084a743a787a3a07376536372a072a371537170313270) = box27686_30_gram2939_run0 :=
  box27686_30_gram2939_run0_eq

private def box27686_30_gram2939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2939_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2939_left : Option (Grid 12) := box27686_30_gram2939_leftRows.map Grid.ofRows
private theorem box27686_30_gram2939_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2939_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2939_left := by decide +kernel

private def box27686_30_gram2939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2939_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2939_right : Option (Grid 12) := box27686_30_gram2939_rightRows.map Grid.ofRows
private theorem box27686_30_gram2939_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2939_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2939_right := by decide +kernel

private def box27686_30_gram2940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2939_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896756175967195718621762121a0984061a5978382738073765387a184a1a051954197315031a62161a584938193a273a6539143904363525371403132a0984043a75273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2940_run0 : Option (Grid 12) := box27686_30_gram2940_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2940_run0_eq : (box27686_30_gram2939_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896756175967195718621762121a0984061a5978382738073765387a184a1a051954197315031a62161a584938193a273a6539143904363525371403132a0984043a75273a07375a154a182a1a471a371)) = box27686_30_gram2940_run0 := by decide +kernel

private def box27686_30_gram2940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2940_run0.bind (run row27686Orientation.signs 15 0x6082607276816081826186b996b896756175967195718621762121a09840))).map Grid.toRows)
private def box27686_30_gram2940_run32 : Option (Grid 12) := box27686_30_gram2940_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2940_run32_eq : (box27686_30_gram2940_run0.bind (run row27686Orientation.signs 15 0x6082607276816081826186b996b896756175967195718621762121a09840)) = box27686_30_gram2940_run32 := by decide +kernel

private theorem box27686_30_gram2940_run : box27686_30_gram2939_left.bind (run row27686Orientation.signs 47 0x6082607276816081826186b996b896756175967195718621762121a0984061a5978382738073765387a184a1a051954197315031a62161a584938193a273a6539143904363525371403132a0984043a75273a07375a154a182a1a471a371) = box27686_30_gram2940_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6082607276816081826186b996b896756175967195718621762121a0984061a5978382738073765387a184a1a051954197315031a62161a584938193a273a6539143904363525371403132a0984043a75273a07375a154a182a1a471a371 box27686_30_gram2940_run0_eq (box27686_30_gram2940_run32_eq)

def box27686_30_gram2940 : Tree 12 := .close 47 0x6082607276816081826186b996b896756175967195718621762121a0984061a5978382738073765387a184a1a051954197315031a62161a584938193a273a6539143904363525371403132a0984043a75273a07375a154a182a1a471a371
private theorem box27686_30_gram2940_checked : box27686_30_gram2940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2939_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2940_run (by decide +kernel)

private def box27686_30_gram2941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2939_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b89675617598a3827386217621a94061a57653984387a184a195719741a621974061a58193a2738273a6539143904363525371984043a732a7527375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2941_run0 : Option (Grid 12) := box27686_30_gram2941_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2941_run0_eq : (box27686_30_gram2939_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b89675617598a3827386217621a94061a57653984387a184a195719741a621974061a58193a2738273a6539143904363525371984043a732a7527375a182a1a471a371)) = box27686_30_gram2941_run0 := by decide +kernel

private def box27686_30_gram2941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2941_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b89675))).map Grid.toRows)
private def box27686_30_gram2941_run32 : Option (Grid 12) := box27686_30_gram2941_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2941_run32_eq : (box27686_30_gram2941_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b89675)) = box27686_30_gram2941_run32 := by decide +kernel

private theorem box27686_30_gram2941_run : box27686_30_gram2939_right.bind (run row27686Orientation.signs 39 0x98b696718621762186b996b89675617598a3827386217621a94061a57653984387a184a195719741a621974061a58193a2738273a6539143904363525371984043a732a7527375a182a1a471a371) = box27686_30_gram2941_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696718621762186b996b89675617598a3827386217621a94061a57653984387a184a195719741a621974061a58193a2738273a6539143904363525371984043a732a7527375a182a1a471a371 box27686_30_gram2941_run0_eq (box27686_30_gram2941_run32_eq)

def box27686_30_gram2941 : Tree 12 := .close 39 0x98b696718621762186b996b89675617598a3827386217621a94061a57653984387a184a195719741a621974061a58193a2738273a6539143904363525371984043a732a7527375a182a1a471a371
private theorem box27686_30_gram2941_checked : box27686_30_gram2941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2939_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2941_run (by decide +kernel)

def box27686_30_gram2939 : Tree 12 := .split 17 0x84a02173807363724031327084a743a787a3a07376536372a072a371537170313270 1 10 (125308936066736) box27686_30_gram2940 box27686_30_gram2941
private theorem box27686_30_gram2939_checked : box27686_30_gram2939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2938_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2939_run box27686_30_gram2939_left_eq box27686_30_gram2939_right_eq box27686_30_gram2940_checked box27686_30_gram2941_checked

private def box27686_30_gram2942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2938_right.bind (run row27686Orientation.signs 15 0x6372765398402173807363724031327084a743a787a3a371537132717031))).map Grid.toRows)
private def box27686_30_gram2942_run0 : Option (Grid 12) := box27686_30_gram2942_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2942_run0_eq : (box27686_30_gram2938_right.bind (run row27686Orientation.signs 15 0x6372765398402173807363724031327084a743a787a3a371537132717031)) = box27686_30_gram2942_run0 := by decide +kernel

private theorem box27686_30_gram2942_run : box27686_30_gram2938_right.bind (run row27686Orientation.signs 15 0x6372765398402173807363724031327084a743a787a3a371537132717031) = box27686_30_gram2942_run0 :=
  box27686_30_gram2942_run0_eq

private def box27686_30_gram2942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2942_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2942_left : Option (Grid 12) := box27686_30_gram2942_leftRows.map Grid.ofRows
private theorem box27686_30_gram2942_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2942_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2942_left := by decide +kernel

private def box27686_30_gram2942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2942_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2942_right : Option (Grid 12) := box27686_30_gram2942_rightRows.map Grid.ofRows
private theorem box27686_30_gram2942_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2942_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2942_right := by decide +kernel

private def box27686_30_gram2943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2942_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197418193527391436372537143a7a273a073765375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2943_run0 : Option (Grid 12) := box27686_30_gram2943_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2943_run0_eq : (box27686_30_gram2942_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197418193527391436372537143a7a273a073765375a182a1a471a371)) = box27686_30_gram2943_run0 := by decide +kernel

private def box27686_30_gram2943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2943_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b89675))).map Grid.toRows)
private def box27686_30_gram2943_run32 : Option (Grid 12) := box27686_30_gram2943_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2943_run32_eq : (box27686_30_gram2943_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b89675)) = box27686_30_gram2943_run32 := by decide +kernel

private theorem box27686_30_gram2943_run : box27686_30_gram2942_left.bind (run row27686Orientation.signs 39 0x98b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197418193527391436372537143a7a273a073765375a182a1a471a371) = box27686_30_gram2943_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197418193527391436372537143a7a273a073765375a182a1a471a371 box27686_30_gram2943_run0_eq (box27686_30_gram2943_run32_eq)

def box27686_30_gram2943 : Tree 12 := .close 39 0x98b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197418193527391436372537143a7a273a073765375a182a1a471a371
private theorem box27686_30_gram2943_checked : box27686_30_gram2943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2942_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2943_run (by decide +kernel)

private def box27686_30_gram2944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2942_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b89675617598a38621762121a0a94061a58273765387a19571a05197415031a62161a58193a273a653984391436352537184a043a732a75273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2944_run0 : Option (Grid 12) := box27686_30_gram2944_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2944_run0_eq : (box27686_30_gram2942_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b89675617598a38621762121a0a94061a58273765387a19571a05197415031a62161a58193a273a653984391436352537184a043a732a75273a07375a1a471a371a051)) = box27686_30_gram2944_run0 := by decide +kernel

private def box27686_30_gram2944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2944_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b89675))).map Grid.toRows)
private def box27686_30_gram2944_run32 : Option (Grid 12) := box27686_30_gram2944_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2944_run32_eq : (box27686_30_gram2944_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b89675)) = box27686_30_gram2944_run32 := by decide +kernel

private theorem box27686_30_gram2944_run : box27686_30_gram2942_right.bind (run row27686Orientation.signs 39 0x98b696718621762186b996b89675617598a38621762121a0a94061a58273765387a19571a05197415031a62161a58193a273a653984391436352537184a043a732a75273a07375a1a471a371a051) = box27686_30_gram2944_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696718621762186b996b89675617598a38621762121a0a94061a58273765387a19571a05197415031a62161a58193a273a653984391436352537184a043a732a75273a07375a1a471a371a051 box27686_30_gram2944_run0_eq (box27686_30_gram2944_run32_eq)

def box27686_30_gram2944 : Tree 12 := .close 39 0x98b696718621762186b996b89675617598a38621762121a0a94061a58273765387a19571a05197415031a62161a58193a273a653984391436352537184a043a732a75273a07375a1a471a371a051
private theorem box27686_30_gram2944_checked : box27686_30_gram2944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2942_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2944_run (by decide +kernel)

def box27686_30_gram2942 : Tree 12 := .split 15 0x6372765398402173807363724031327084a743a787a3a371537132717031 1 10 (125308936066736) box27686_30_gram2943 box27686_30_gram2944
private theorem box27686_30_gram2942_checked : box27686_30_gram2942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2938_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2942_run box27686_30_gram2942_left_eq box27686_30_gram2942_right_eq box27686_30_gram2943_checked box27686_30_gram2944_checked

def box27686_30_gram2938 : Tree 12 := .split 4 0x507375a1a4717031 3 7 (86332350202833) box27686_30_gram2939 box27686_30_gram2942
private theorem box27686_30_gram2938_checked : box27686_30_gram2938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2930_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2938_run box27686_30_gram2938_left_eq box27686_30_gram2938_right_eq box27686_30_gram2939_checked box27686_30_gram2942_checked

def box27686_30_gram2930 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram2931 box27686_30_gram2938
theorem box27686_30_gram2930_checked : box27686_30_gram2930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2929_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2930_run box27686_30_gram2930_left_eq box27686_30_gram2930_right_eq box27686_30_gram2931_checked box27686_30_gram2938_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
