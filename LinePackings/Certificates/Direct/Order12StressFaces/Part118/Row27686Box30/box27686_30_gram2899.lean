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
private def box27686_30_gram2899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2898_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_30_gram2899_run0 : Option (Grid 12) := box27686_30_gram2899_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2899_run0_eq : (box27686_30_gram2898_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_30_gram2899_run0 := by decide +kernel

private theorem box27686_30_gram2899_run : box27686_30_gram2898_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_30_gram2899_run0 :=
  box27686_30_gram2899_run0_eq

private def box27686_30_gram2899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2899_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2899_left : Option (Grid 12) := box27686_30_gram2899_leftRows.map Grid.ofRows
private theorem box27686_30_gram2899_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2899_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2899_left := by decide +kernel

private def box27686_30_gram2899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2899_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2899_right : Option (Grid 12) := box27686_30_gram2899_rightRows.map Grid.ofRows
private theorem box27686_30_gram2899_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2899_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2899_right := by decide +kernel

private def box27686_30_gram2900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2899_left.bind (run row27686Orientation.signs 14 0x984084a08073a051403184a787a3a073507375a1a471a37163717031))).map Grid.toRows)
private def box27686_30_gram2900_run0 : Option (Grid 12) := box27686_30_gram2900_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2900_run0_eq : (box27686_30_gram2899_left.bind (run row27686Orientation.signs 14 0x984084a08073a051403184a787a3a073507375a1a471a37163717031)) = box27686_30_gram2900_run0 := by decide +kernel

private theorem box27686_30_gram2900_run : box27686_30_gram2899_left.bind (run row27686Orientation.signs 14 0x984084a08073a051403184a787a3a073507375a1a471a37163717031) = box27686_30_gram2900_run0 :=
  box27686_30_gram2900_run0_eq

private def box27686_30_gram2900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2900_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2900_left : Option (Grid 12) := box27686_30_gram2900_leftRows.map Grid.ofRows
private theorem box27686_30_gram2900_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2900_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2900_left := by decide +kernel

private def box27686_30_gram2900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2900_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2900_right : Option (Grid 12) := box27686_30_gram2900_rightRows.map Grid.ofRows
private theorem box27686_30_gram2900_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2900_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2900_right := by decide +kernel

private def box27686_30_gram2901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2900_left.bind (run row27686Orientation.signs 20 0x63728193217376539843914384713270984043a787a38493819391436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2901_run0 : Option (Grid 12) := box27686_30_gram2901_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2901_run0_eq : (box27686_30_gram2900_left.bind (run row27686Orientation.signs 20 0x63728193217376539843914384713270984043a787a38493819391436372a3715371437170313270)) = box27686_30_gram2901_run0 := by decide +kernel

private theorem box27686_30_gram2901_run : box27686_30_gram2900_left.bind (run row27686Orientation.signs 20 0x63728193217376539843914384713270984043a787a38493819391436372a3715371437170313270) = box27686_30_gram2901_run0 :=
  box27686_30_gram2901_run0_eq

private def box27686_30_gram2901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2901_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2901_left : Option (Grid 12) := box27686_30_gram2901_leftRows.map Grid.ofRows
private theorem box27686_30_gram2901_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2901_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2901_left := by decide +kernel

private def box27686_30_gram2901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2901_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2901_right : Option (Grid 12) := box27686_30_gram2901_rightRows.map Grid.ofRows
private theorem box27686_30_gram2901_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2901_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2901_right := by decide +kernel

private def box27686_30_gram2902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2901_left.bind (run row27686Orientation.signs 32 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a184a1a6218621a940984061a584938193a2738273527391738073a653904363525371403132a043a7a675917497835273a07387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2902_run0 : Option (Grid 12) := box27686_30_gram2902_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2902_run0_eq : (box27686_30_gram2901_left.bind (run row27686Orientation.signs 32 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a184a1a6218621a940984061a584938193a2738273527391738073a653904363525371403132a043a7a675917497835273a07387a175a184a182a1a471a371a051)) = box27686_30_gram2902_run0 := by decide +kernel

private def box27686_30_gram2902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2902_run0.bind (run row27686Orientation.signs 20 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a1))).map Grid.toRows)
private def box27686_30_gram2902_run32 : Option (Grid 12) := box27686_30_gram2902_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2902_run32_eq : (box27686_30_gram2902_run0.bind (run row27686Orientation.signs 20 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a1)) = box27686_30_gram2902_run32 := by decide +kernel

private theorem box27686_30_gram2902_run : box27686_30_gram2901_left.bind (run row27686Orientation.signs 52 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a184a1a6218621a940984061a584938193a2738273527391738073a653904363525371403132a043a7a675917497835273a07387a175a184a182a1a471a371a051) = box27686_30_gram2902_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a184a1a6218621a940984061a584938193a2738273527391738073a653904363525371403132a043a7a675917497835273a07387a175a184a182a1a471a371a051 box27686_30_gram2902_run0_eq (box27686_30_gram2902_run32_eq)

def box27686_30_gram2902 : Tree 12 := .close 52 0x409898b69675807396719571973186217621984086b996b861a5917496a3978382737653635287a184a1a6218621a940984061a584938193a2738273527391738073a653904363525371403132a043a7a675917497835273a07387a175a184a182a1a471a371a051
private theorem box27686_30_gram2902_checked : box27686_30_gram2902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2901_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2902_run (by decide +kernel)

private def box27686_30_gram2903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2901_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984086b996b861a598a396a397838273807376539843635287a184a1a6218621a940974061a581935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2903_run0 : Option (Grid 12) := box27686_30_gram2903_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2903_run0_eq : (box27686_30_gram2901_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984086b996b861a598a396a397838273807376539843635287a184a1a6218621a940974061a581935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371)) = box27686_30_gram2903_run0 := by decide +kernel

private def box27686_30_gram2903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2903_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696759671957186217621984086b996b861a598a396a39783))).map Grid.toRows)
private def box27686_30_gram2903_run32 : Option (Grid 12) := box27686_30_gram2903_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2903_run32_eq : (box27686_30_gram2903_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696759671957186217621984086b996b861a598a396a39783)) = box27686_30_gram2903_run32 := by decide +kernel

private theorem box27686_30_gram2903_run : box27686_30_gram2901_right.bind (run row27686Orientation.signs 47 0x86b996b898b696759671957186217621984086b996b861a598a396a397838273807376539843635287a184a1a6218621a940974061a581935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371) = box27686_30_gram2903_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696759671957186217621984086b996b861a598a396a397838273807376539843635287a184a1a6218621a940974061a581935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371 box27686_30_gram2903_run0_eq (box27686_30_gram2903_run32_eq)

def box27686_30_gram2903 : Tree 12 := .close 47 0x86b996b898b696759671957186217621984086b996b861a598a396a397838273807376539843635287a184a1a6218621a940974061a581935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371
private theorem box27686_30_gram2903_checked : box27686_30_gram2903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2901_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2903_run (by decide +kernel)

def box27686_30_gram2901 : Tree 12 := .split 20 0x63728193217376539843914384713270984043a787a38493819391436372a3715371437170313270 1 10 (125308936066736) box27686_30_gram2902 box27686_30_gram2903
private theorem box27686_30_gram2901_checked : box27686_30_gram2901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2900_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2901_run box27686_30_gram2901_left_eq box27686_30_gram2901_right_eq box27686_30_gram2902_checked box27686_30_gram2903_checked

private def box27686_30_gram2904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2900_right.bind (run row27686Orientation.signs 15 0x6372819321737653914363723270984043a78493a3716371537132717031))).map Grid.toRows)
private def box27686_30_gram2904_run0 : Option (Grid 12) := box27686_30_gram2904_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2904_run0_eq : (box27686_30_gram2900_right.bind (run row27686Orientation.signs 15 0x6372819321737653914363723270984043a78493a3716371537132717031)) = box27686_30_gram2904_run0 := by decide +kernel

private theorem box27686_30_gram2904_run : box27686_30_gram2900_right.bind (run row27686Orientation.signs 15 0x6372819321737653914363723270984043a78493a3716371537132717031) = box27686_30_gram2904_run0 :=
  box27686_30_gram2904_run0_eq

private def box27686_30_gram2904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2904_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2904_left : Option (Grid 12) := box27686_30_gram2904_leftRows.map Grid.ofRows
private theorem box27686_30_gram2904_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2904_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2904_left := by decide +kernel

private def box27686_30_gram2904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2904_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2904_right : Option (Grid 12) := box27686_30_gram2904_rightRows.map Grid.ofRows
private theorem box27686_30_gram2904_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2904_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2904_right := by decide +kernel

private def box27686_30_gram2905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2904_left.bind (run row27686Orientation.signs 32 0x862186b996b896756175819391739671957197318621762121a0984061a59174978382738073765387a184a1a05190315031a62184a061a5849381939173a65363525371403191749783a273527387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2905_run0 : Option (Grid 12) := box27686_30_gram2905_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2905_run0_eq : (box27686_30_gram2904_left.bind (run row27686Orientation.signs 32 0x862186b996b896756175819391739671957197318621762121a0984061a59174978382738073765387a184a1a05190315031a62184a061a5849381939173a65363525371403191749783a273527387a175a182a1a471a371)) = box27686_30_gram2905_run0 := by decide +kernel

private def box27686_30_gram2905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2905_run0.bind (run row27686Orientation.signs 12 0x862186b996b8967561758193917396719571973186217621))).map Grid.toRows)
private def box27686_30_gram2905_run32 : Option (Grid 12) := box27686_30_gram2905_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2905_run32_eq : (box27686_30_gram2905_run0.bind (run row27686Orientation.signs 12 0x862186b996b8967561758193917396719571973186217621)) = box27686_30_gram2905_run32 := by decide +kernel

private theorem box27686_30_gram2905_run : box27686_30_gram2904_left.bind (run row27686Orientation.signs 44 0x862186b996b896756175819391739671957197318621762121a0984061a59174978382738073765387a184a1a05190315031a62184a061a5849381939173a65363525371403191749783a273527387a175a182a1a471a371) = box27686_30_gram2905_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862186b996b896756175819391739671957197318621762121a0984061a59174978382738073765387a184a1a05190315031a62184a061a5849381939173a65363525371403191749783a273527387a175a182a1a471a371 box27686_30_gram2905_run0_eq (box27686_30_gram2905_run32_eq)

def box27686_30_gram2905 : Tree 12 := .close 44 0x862186b996b896756175819391739671957197318621762121a0984061a59174978382738073765387a184a1a05190315031a62184a061a5849381939173a65363525371403191749783a273527387a175a182a1a471a371
private theorem box27686_30_gram2905_checked : box27686_30_gram2905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2904_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2905_run (by decide +kernel)

private def box27686_30_gram2906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2904_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967595718621762121a0984086b996b861a596a397838273807376539843635287a184a1a0515031a621862184a0a940974061a5849381935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2906_run0 : Option (Grid 12) := box27686_30_gram2906_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2906_run0_eq : (box27686_30_gram2904_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967595718621762121a0984086b996b861a596a397838273807376539843635287a184a1a0515031a621862184a0a940974061a5849381935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371a051)) = box27686_30_gram2906_run0 := by decide +kernel

private def box27686_30_gram2906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2906_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967595718621762121a0984086b996b861a596a3978382738073765398436352))).map Grid.toRows)
private def box27686_30_gram2906_run32 : Option (Grid 12) := box27686_30_gram2906_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2906_run32_eq : (box27686_30_gram2906_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967595718621762121a0984086b996b861a596a3978382738073765398436352)) = box27686_30_gram2906_run32 := by decide +kernel

private theorem box27686_30_gram2906_run : box27686_30_gram2904_right.bind (run row27686Orientation.signs 51 0x86b996b898b6967595718621762121a0984086b996b861a596a397838273807376539843635287a184a1a0515031a621862184a0a940974061a5849381935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371a051) = box27686_30_gram2906_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b6967595718621762121a0984086b996b861a596a397838273807376539843635287a184a1a0515031a621862184a0a940974061a5849381935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371a051 box27686_30_gram2906_run0_eq (box27686_30_gram2906_run32_eq)

def box27686_30_gram2906 : Tree 12 := .close 51 0x86b996b898b6967595718621762121a0984086b996b861a596a397838273807376539843635287a184a1a0515031a621862184a0a940974061a5849381935273a6539143904363525371403143a7a6759783a27382735273a07387a175a182a1a471a371a051
private theorem box27686_30_gram2906_checked : box27686_30_gram2906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2904_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2906_run (by decide +kernel)

def box27686_30_gram2904 : Tree 12 := .split 15 0x6372819321737653914363723270984043a78493a3716371537132717031 1 10 (125308936066736) box27686_30_gram2905 box27686_30_gram2906
private theorem box27686_30_gram2904_checked : box27686_30_gram2904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2900_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2904_run box27686_30_gram2904_left_eq box27686_30_gram2904_right_eq box27686_30_gram2905_checked box27686_30_gram2906_checked

def box27686_30_gram2900 : Tree 12 := .split 14 0x984084a08073a051403184a787a3a073507375a1a471a37163717031 3 7 (74600751203487) box27686_30_gram2901 box27686_30_gram2904
private theorem box27686_30_gram2900_checked : box27686_30_gram2900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2899_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2900_run box27686_30_gram2900_left_eq box27686_30_gram2900_right_eq box27686_30_gram2901_checked box27686_30_gram2904_checked

private def box27686_30_gram2907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2899_right.bind (run row27686Orientation.signs 5 0x403187a375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2907_run0 : Option (Grid 12) := box27686_30_gram2907_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2907_run0_eq : (box27686_30_gram2899_right.bind (run row27686Orientation.signs 5 0x403187a375a1a471a371)) = box27686_30_gram2907_run0 := by decide +kernel

private theorem box27686_30_gram2907_run : box27686_30_gram2899_right.bind (run row27686Orientation.signs 5 0x403187a375a1a471a371) = box27686_30_gram2907_run0 :=
  box27686_30_gram2907_run0_eq

private def box27686_30_gram2907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2907_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2907_left : Option (Grid 12) := box27686_30_gram2907_leftRows.map Grid.ofRows
private theorem box27686_30_gram2907_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2907_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2907_left := by decide +kernel

private def box27686_30_gram2907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2907_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2907_right : Option (Grid 12) := box27686_30_gram2907_rightRows.map Grid.ofRows
private theorem box27686_30_gram2907_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2907_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2907_right := by decide +kernel

private def box27686_30_gram2908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2907_left.bind (run row27686Orientation.signs 17 0x84a08193217380739143637240313270984084a743a787a3a0738073a37153717031))).map Grid.toRows)
private def box27686_30_gram2908_run0 : Option (Grid 12) := box27686_30_gram2908_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2908_run0_eq : (box27686_30_gram2907_left.bind (run row27686Orientation.signs 17 0x84a08193217380739143637240313270984084a743a787a3a0738073a37153717031)) = box27686_30_gram2908_run0 := by decide +kernel

private theorem box27686_30_gram2908_run : box27686_30_gram2907_left.bind (run row27686Orientation.signs 17 0x84a08193217380739143637240313270984084a743a787a3a0738073a37153717031) = box27686_30_gram2908_run0 :=
  box27686_30_gram2908_run0_eq

private def box27686_30_gram2908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2908_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2908_left : Option (Grid 12) := box27686_30_gram2908_leftRows.map Grid.ofRows
private theorem box27686_30_gram2908_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2908_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2908_left := by decide +kernel

private def box27686_30_gram2908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2908_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2908_right : Option (Grid 12) := box27686_30_gram2908_rightRows.map Grid.ofRows
private theorem box27686_30_gram2908_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2908_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2908_right := by decide +kernel

private def box27686_30_gram2909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2908_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617598a39783827387a19671973186217621a940984061a584938193a0738073a6537653914390436352847153714031984043a7a9838273527387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2909_run0 : Option (Grid 12) := box27686_30_gram2909_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2909_run0_eq : (box27686_30_gram2908_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617598a39783827387a19671973186217621a940984061a584938193a0738073a6537653914390436352847153714031984043a7a9838273527387a175a182a1a471a371)) = box27686_30_gram2909_run0 := by decide +kernel

private def box27686_30_gram2909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2909_run0.bind (run row27686Orientation.signs 8 0x98b696718621762186b996b8617598a3))).map Grid.toRows)
private def box27686_30_gram2909_run32 : Option (Grid 12) := box27686_30_gram2909_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2909_run32_eq : (box27686_30_gram2909_run0.bind (run row27686Orientation.signs 8 0x98b696718621762186b996b8617598a3)) = box27686_30_gram2909_run32 := by decide +kernel

private theorem box27686_30_gram2909_run : box27686_30_gram2908_left.bind (run row27686Orientation.signs 40 0x98b696718621762186b996b8617598a39783827387a19671973186217621a940984061a584938193a0738073a6537653914390436352847153714031984043a7a9838273527387a175a182a1a471a371) = box27686_30_gram2909_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696718621762186b996b8617598a39783827387a19671973186217621a940984061a584938193a0738073a6537653914390436352847153714031984043a7a9838273527387a175a182a1a471a371 box27686_30_gram2909_run0_eq (box27686_30_gram2909_run32_eq)

def box27686_30_gram2909 : Tree 12 := .close 40 0x98b696718621762186b996b8617598a39783827387a19671973186217621a940984061a584938193a0738073a6537653914390436352847153714031984043a7a9838273527387a175a182a1a471a371
private theorem box27686_30_gram2909_checked : box27686_30_gram2909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2908_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2909_run (by decide +kernel)

private def box27686_30_gram2910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2908_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a7527375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2910_run0 : Option (Grid 12) := box27686_30_gram2910_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2910_run0_eq : (box27686_30_gram2908_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a7527375a182a1a471a371)) = box27686_30_gram2910_run0 := by decide +kernel

private theorem box27686_30_gram2910_run : box27686_30_gram2908_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a7527375a182a1a471a371) = box27686_30_gram2910_run0 :=
  box27686_30_gram2910_run0_eq

def box27686_30_gram2910 : Tree 12 := .close 32 0x98b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a7527375a182a1a471a371
private theorem box27686_30_gram2910_checked : box27686_30_gram2910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2908_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2910_run (by decide +kernel)

def box27686_30_gram2908 : Tree 12 := .split 17 0x84a08193217380739143637240313270984084a743a787a3a0738073a37153717031 1 10 (125308936066736) box27686_30_gram2909 box27686_30_gram2910
private theorem box27686_30_gram2908_checked : box27686_30_gram2908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2907_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2908_run box27686_30_gram2908_left_eq box27686_30_gram2908_right_eq box27686_30_gram2909_checked box27686_30_gram2910_checked

private def box27686_30_gram2911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2907_right.bind (run row27686Orientation.signs 16 0x6372765363728193217391433270984084a743a787a38073a371537143717031))).map Grid.toRows)
private def box27686_30_gram2911_run0 : Option (Grid 12) := box27686_30_gram2911_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2911_run0_eq : (box27686_30_gram2907_right.bind (run row27686Orientation.signs 16 0x6372765363728193217391433270984084a743a787a38073a371537143717031)) = box27686_30_gram2911_run0 := by decide +kernel

private theorem box27686_30_gram2911_run : box27686_30_gram2907_right.bind (run row27686Orientation.signs 16 0x6372765363728193217391433270984084a743a787a38073a371537143717031) = box27686_30_gram2911_run0 :=
  box27686_30_gram2911_run0_eq

private def box27686_30_gram2911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2911_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2911_left : Option (Grid 12) := box27686_30_gram2911_leftRows.map Grid.ofRows
private theorem box27686_30_gram2911_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2911_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2911_left := by decide +kernel

private def box27686_30_gram2911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2911_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2911_right : Option (Grid 12) := box27686_30_gram2911_rightRows.map Grid.ofRows
private theorem box27686_30_gram2911_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2911_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2911_right := by decide +kernel

private def box27686_30_gram2912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2911_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621984096b86175978382738073984387a184a1847197318621762161a5849381938273a6537653914363525371403132a0984043a75273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2912_run0 : Option (Grid 12) := box27686_30_gram2912_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2912_run0_eq : (box27686_30_gram2911_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621984096b86175978382738073984387a184a1847197318621762161a5849381938273a6537653914363525371403132a0984043a75273a073807387a175a182a1a471a371)) = box27686_30_gram2912_run0 := by decide +kernel

private def box27686_30_gram2912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2912_run0.bind (run row27686Orientation.signs 8 0x409898b69671847186217621984096b8))).map Grid.toRows)
private def box27686_30_gram2912_run32 : Option (Grid 12) := box27686_30_gram2912_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2912_run32_eq : (box27686_30_gram2912_run0.bind (run row27686Orientation.signs 8 0x409898b69671847186217621984096b8)) = box27686_30_gram2912_run32 := by decide +kernel

private theorem box27686_30_gram2912_run : box27686_30_gram2911_left.bind (run row27686Orientation.signs 40 0x409898b69671847186217621984096b86175978382738073984387a184a1847197318621762161a5849381938273a6537653914363525371403132a0984043a75273a073807387a175a182a1a471a371) = box27686_30_gram2912_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b69671847186217621984096b86175978382738073984387a184a1847197318621762161a5849381938273a6537653914363525371403132a0984043a75273a073807387a175a182a1a471a371 box27686_30_gram2912_run0_eq (box27686_30_gram2912_run32_eq)

def box27686_30_gram2912 : Tree 12 := .close 40 0x409898b69671847186217621984096b86175978382738073984387a184a1847197318621762161a5849381938273a6537653914363525371403132a0984043a75273a073807387a175a182a1a471a371
private theorem box27686_30_gram2912_checked : box27686_30_gram2912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2911_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2912_run (by decide +kernel)

private def box27686_30_gram2913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2911_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b89675617598a38273984387a184a1967195718471973186217621a94061a581938273a653765391439043635253714031984043a787a35273a073807375a184a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2913_run0 : Option (Grid 12) := box27686_30_gram2913_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2913_run0_eq : (box27686_30_gram2911_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b89675617598a38273984387a184a1967195718471973186217621a94061a581938273a653765391439043635253714031984043a787a35273a073807375a184a182a1a471a371)) = box27686_30_gram2913_run0 := by decide +kernel

private def box27686_30_gram2913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2913_run0.bind (run row27686Orientation.signs 9 0x98b696718621762186b996b89675617598a3))).map Grid.toRows)
private def box27686_30_gram2913_run32 : Option (Grid 12) := box27686_30_gram2913_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2913_run32_eq : (box27686_30_gram2913_run0.bind (run row27686Orientation.signs 9 0x98b696718621762186b996b89675617598a3)) = box27686_30_gram2913_run32 := by decide +kernel

private theorem box27686_30_gram2913_run : box27686_30_gram2911_right.bind (run row27686Orientation.signs 41 0x98b696718621762186b996b89675617598a38273984387a184a1967195718471973186217621a94061a581938273a653765391439043635253714031984043a787a35273a073807375a184a182a1a471a371) = box27686_30_gram2913_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696718621762186b996b89675617598a38273984387a184a1967195718471973186217621a94061a581938273a653765391439043635253714031984043a787a35273a073807375a184a182a1a471a371 box27686_30_gram2913_run0_eq (box27686_30_gram2913_run32_eq)

def box27686_30_gram2913 : Tree 12 := .close 41 0x98b696718621762186b996b89675617598a38273984387a184a1967195718471973186217621a94061a581938273a653765391439043635253714031984043a787a35273a073807375a184a182a1a471a371
private theorem box27686_30_gram2913_checked : box27686_30_gram2913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2911_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2913_run (by decide +kernel)

def box27686_30_gram2911 : Tree 12 := .split 16 0x6372765363728193217391433270984084a743a787a38073a371537143717031 1 10 (125308936066736) box27686_30_gram2912 box27686_30_gram2913
private theorem box27686_30_gram2911_checked : box27686_30_gram2911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2907_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2911_run box27686_30_gram2911_left_eq box27686_30_gram2911_right_eq box27686_30_gram2912_checked box27686_30_gram2913_checked

def box27686_30_gram2907 : Tree 12 := .split 5 0x403187a375a1a471a371 3 7 (74600751203487) box27686_30_gram2908 box27686_30_gram2911
private theorem box27686_30_gram2907_checked : box27686_30_gram2907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2899_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2907_run box27686_30_gram2907_left_eq box27686_30_gram2907_right_eq box27686_30_gram2908_checked box27686_30_gram2911_checked

def box27686_30_gram2899 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-62734214503372) box27686_30_gram2900 box27686_30_gram2907
theorem box27686_30_gram2899_checked : box27686_30_gram2899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2898_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2899_run box27686_30_gram2899_left_eq box27686_30_gram2899_right_eq box27686_30_gram2900_checked box27686_30_gram2907_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
