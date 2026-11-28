module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram2568_run : box27686_31_gram2567_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2567_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2567_left

private def box27686_31_gram2568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2567_left 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2568_left : Option (Grid 12) := box27686_31_gram2568_leftRows.map Grid.ofRows
private theorem box27686_31_gram2568_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2567_left 0 0 1 7 (-84797596348971) false = box27686_31_gram2568_left := by decide +kernel

private def box27686_31_gram2568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2567_left 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2568_right : Option (Grid 12) := box27686_31_gram2568_rightRows.map Grid.ofRows
private theorem box27686_31_gram2568_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2567_left 0 0 1 7 (-84797596348971) true = box27686_31_gram2568_right := by decide +kernel

private def box27686_31_gram2569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2568_left.bind (run row27686Orientation.signs 13 0x984084a787a340318073507375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_31_gram2569_run0 : Option (Grid 12) := box27686_31_gram2569_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2569_run0_eq : (box27686_31_gram2568_left.bind (run row27686Orientation.signs 13 0x984084a787a340318073507375a1a471a3716371437197317031)) = box27686_31_gram2569_run0 := by decide +kernel

private theorem box27686_31_gram2569_run : box27686_31_gram2568_left.bind (run row27686Orientation.signs 13 0x984084a787a340318073507375a1a471a3716371437197317031) = box27686_31_gram2569_run0 :=
  box27686_31_gram2569_run0_eq

private def box27686_31_gram2569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2569_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2569_left : Option (Grid 12) := box27686_31_gram2569_leftRows.map Grid.ofRows
private theorem box27686_31_gram2569_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2569_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2569_left := by decide +kernel

private def box27686_31_gram2569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2569_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2569_right : Option (Grid 12) := box27686_31_gram2569_rightRows.map Grid.ofRows
private theorem box27686_31_gram2569_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2569_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2569_right := by decide +kernel

private def box27686_31_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2569_left.bind (run row27686Orientation.signs 9 0x217363723270984084938073537143717031))).map Grid.toRows)
private def box27686_31_gram2570_run0 : Option (Grid 12) := box27686_31_gram2570_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2570_run0_eq : (box27686_31_gram2569_left.bind (run row27686Orientation.signs 9 0x217363723270984084938073537143717031)) = box27686_31_gram2570_run0 := by decide +kernel

private theorem box27686_31_gram2570_run : box27686_31_gram2569_left.bind (run row27686Orientation.signs 9 0x217363723270984084938073537143717031) = box27686_31_gram2570_run0 :=
  box27686_31_gram2570_run0_eq

private def box27686_31_gram2570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2570_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2570_left : Option (Grid 12) := box27686_31_gram2570_leftRows.map Grid.ofRows
private theorem box27686_31_gram2570_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2570_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2570_left := by decide +kernel

private def box27686_31_gram2570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2570_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2570_right : Option (Grid 12) := box27686_31_gram2570_rightRows.map Grid.ofRows
private theorem box27686_31_gram2570_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2570_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2570_right := by decide +kernel

private def box27686_31_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2570_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2571_run0 : Option (Grid 12) := box27686_31_gram2571_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2571_run0_eq : (box27686_31_gram2570_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341)) = box27686_31_gram2571_run0 := by decide +kernel

private def box27686_31_gram2571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2571_run0.bind (run row27686Orientation.signs 25 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740))).map Grid.toRows)
private def box27686_31_gram2571_run32 : Option (Grid 12) := box27686_31_gram2571_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2571_run32_eq : (box27686_31_gram2571_run0.bind (run row27686Orientation.signs 25 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740)) = box27686_31_gram2571_run32 := by decide +kernel

private theorem box27686_31_gram2571_run : box27686_31_gram2570_left.bind (run row27686Orientation.signs 57 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341) = box27686_31_gram2571_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341 box27686_31_gram2571_run0_eq (box27686_31_gram2571_run32_eq)

def box27686_31_gram2571 : Tree 12 := .close 57 0x98b698739671862176219740914086b996b861a597a387a396a390a38193a983987382739143a3414031a6218621a9409740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341
private theorem box27686_31_gram2571_checked : box27686_31_gram2571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2570_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2571_run (by decide +kernel)

private def box27686_31_gram2572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2570_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a27382732173914376926352a341a62192a032a0a9409740914043a761a587a392a390a3a273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2572_run0 : Option (Grid 12) := box27686_31_gram2572_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2572_run0_eq : (box27686_31_gram2570_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a27382732173914376926352a341a62192a032a0a9409740914043a761a587a392a390a3a273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341)) = box27686_31_gram2572_run0 := by decide +kernel

private def box27686_31_gram2572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2572_run0.bind (run row27686Orientation.signs 24 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a2738273))).map Grid.toRows)
private def box27686_31_gram2572_run32 : Option (Grid 12) := box27686_31_gram2572_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2572_run32_eq : (box27686_31_gram2572_run0.bind (run row27686Orientation.signs 24 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a2738273)) = box27686_31_gram2572_run32 := by decide +kernel

private theorem box27686_31_gram2572_run : box27686_31_gram2570_right.bind (run row27686Orientation.signs 56 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a27382732173914376926352a341a62192a032a0a9409740914043a761a587a392a390a3a273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341) = box27686_31_gram2572_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a27382732173914376926352a341a62192a032a0a9409740914043a761a587a392a390a3a273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341 box27686_31_gram2572_run0_eq (box27686_31_gram2572_run32_eq)

def box27686_31_gram2572 : Tree 12 := .close 56 0x96b898b698739671862176219740914086b996b861a596714031a6218621762186b961a596a390a381939873a27382732173914376926352a341a62192a032a0a9409740914043a761a587a392a390a3a273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341
private theorem box27686_31_gram2572_checked : box27686_31_gram2572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2570_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2572_run (by decide +kernel)

def box27686_31_gram2570 : Tree 12 := .split 9 0x217363723270984084938073537143717031 1 10 (148073848626440) box27686_31_gram2571 box27686_31_gram2572
private theorem box27686_31_gram2570_checked : box27686_31_gram2570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2569_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2570_run box27686_31_gram2570_left_eq box27686_31_gram2570_right_eq box27686_31_gram2571_checked box27686_31_gram2572_checked

private def box27686_31_gram2573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2569_right.bind (run row27686Orientation.signs 13 0x9043637240313270984084932173807363715371437132717031))).map Grid.toRows)
private def box27686_31_gram2573_run0 : Option (Grid 12) := box27686_31_gram2573_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2573_run0_eq : (box27686_31_gram2569_right.bind (run row27686Orientation.signs 13 0x9043637240313270984084932173807363715371437132717031)) = box27686_31_gram2573_run0 := by decide +kernel

private theorem box27686_31_gram2573_run : box27686_31_gram2569_right.bind (run row27686Orientation.signs 13 0x9043637240313270984084932173807363715371437132717031) = box27686_31_gram2573_run0 :=
  box27686_31_gram2573_run0_eq

private def box27686_31_gram2573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2573_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2573_left : Option (Grid 12) := box27686_31_gram2573_leftRows.map Grid.ofRows
private theorem box27686_31_gram2573_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2573_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2573_left := by decide +kernel

private def box27686_31_gram2573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2573_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2573_right : Option (Grid 12) := box27686_31_gram2573_rightRows.map Grid.ofRows
private theorem box27686_31_gram2573_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2573_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2573_right := by decide +kernel

private def box27686_31_gram2574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2573_left.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a940974086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a3414031a940974043a7a67587a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2574_run0 : Option (Grid 12) := box27686_31_gram2574_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2574_run0_eq : (box27686_31_gram2573_left.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a940974086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a3414031a940974043a7a67587a35273a07375a182a1a471a051a341)) = box27686_31_gram2574_run0 := by decide +kernel

private def box27686_31_gram2574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2574_run0.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a9409740))).map Grid.toRows)
private def box27686_31_gram2574_run32 : Option (Grid 12) := box27686_31_gram2574_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2574_run32_eq : (box27686_31_gram2574_run0.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a9409740)) = box27686_31_gram2574_run32 := by decide +kernel

private theorem box27686_31_gram2574_run : box27686_31_gram2573_left.bind (run row27686Orientation.signs 64 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a940974086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a3414031a940974043a7a67587a35273a07375a182a1a471a051a341) = box27686_31_gram2574_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a940974086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a3414031a940974043a7a67587a35273a07375a182a1a471a051a341 box27686_31_gram2574_run0_eq (box27686_31_gram2574_run32_eq)

def box27686_31_gram2574 : Tree 12 := .close 64 0x96b898b6987396718621762121a09740914086b996b861a597a387a396a390a38193a98398738273914376926352a051a3415031a621862192a021a0a940974086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a3414031a940974043a7a67587a35273a07375a182a1a471a051a341
private theorem box27686_31_gram2574_checked : box27686_31_gram2574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2573_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2574_run (by decide +kernel)

private def box27686_31_gram2575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2573_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173914363524031a62132a021a0a940974043a761a587a390a3a2735273a073a653765363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2575_run0 : Option (Grid 12) := box27686_31_gram2575_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2575_run0_eq : (box27686_31_gram2573_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173914363524031a62132a021a0a940974043a761a587a390a3a2735273a073a653765363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341)) = box27686_31_gram2575_run0 := by decide +kernel

private def box27686_31_gram2575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2575_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173))).map Grid.toRows)
private def box27686_31_gram2575_run32 : Option (Grid 12) := box27686_31_gram2575_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2575_run32_eq : (box27686_31_gram2575_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173)) = box27686_31_gram2575_run32 := by decide +kernel

private def box27686_31_gram2575_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2575_run32.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_31_gram2575_run64 : Option (Grid 12) := box27686_31_gram2575_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2575_run64_eq : (box27686_31_gram2575_run32.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_31_gram2575_run64 := by decide +kernel

private theorem box27686_31_gram2575_run : box27686_31_gram2573_right.bind (run row27686Orientation.signs 66 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173914363524031a62132a021a0a940974043a761a587a390a3a2735273a073a653765363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341) = box27686_31_gram2575_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173914363524031a62132a021a0a940974043a761a587a390a3a2735273a073a653765363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341 box27686_31_gram2575_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173 box27686_31_gram2575_run32_eq (box27686_31_gram2575_run64_eq))

def box27686_31_gram2575 : Tree 12 := .close 66 0x63b8b39898b69873967186217621632132a086b996b861a587a381939873a273827321739671a341a6218621762132a0974086b961a596a390a381939873a27382732173914363524031a62132a021a0a940974043a761a587a390a3a2735273a073a653765363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341
private theorem box27686_31_gram2575_checked : box27686_31_gram2575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2573_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2575_run (by decide +kernel)

def box27686_31_gram2573 : Tree 12 := .split 13 0x9043637240313270984084932173807363715371437132717031 1 10 (148073848626440) box27686_31_gram2574 box27686_31_gram2575
private theorem box27686_31_gram2573_checked : box27686_31_gram2573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2569_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2573_run box27686_31_gram2573_left_eq box27686_31_gram2573_right_eq box27686_31_gram2574_checked box27686_31_gram2575_checked

def box27686_31_gram2569 : Tree 12 := .split 13 0x984084a787a340318073507375a1a471a3716371437197317031 3 7 (51527598439919) box27686_31_gram2570 box27686_31_gram2573
private theorem box27686_31_gram2569_checked : box27686_31_gram2569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2568_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2569_run box27686_31_gram2569_left_eq box27686_31_gram2569_right_eq box27686_31_gram2570_checked box27686_31_gram2573_checked

private def box27686_31_gram2576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2568_right.bind (run row27686Orientation.signs 7 0xa675507375a1a471a37163719731))).map Grid.toRows)
private def box27686_31_gram2576_run0 : Option (Grid 12) := box27686_31_gram2576_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2576_run0_eq : (box27686_31_gram2568_right.bind (run row27686Orientation.signs 7 0xa675507375a1a471a37163719731)) = box27686_31_gram2576_run0 := by decide +kernel

private theorem box27686_31_gram2576_run : box27686_31_gram2568_right.bind (run row27686Orientation.signs 7 0xa675507375a1a471a37163719731) = box27686_31_gram2576_run0 :=
  box27686_31_gram2576_run0_eq

private def box27686_31_gram2576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2576_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2576_left : Option (Grid 12) := box27686_31_gram2576_leftRows.map Grid.ofRows
private theorem box27686_31_gram2576_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2576_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2576_left := by decide +kernel

private def box27686_31_gram2576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2576_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2576_right : Option (Grid 12) := box27686_31_gram2576_rightRows.map Grid.ofRows
private theorem box27686_31_gram2576_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2576_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2576_right := by decide +kernel

private def box27686_31_gram2577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2576_left.bind (run row27686Orientation.signs 26 0x61a5a273a653a341a940974043a76352a341984084a743a75273217380736372a051a34150314031327043a787a3a37153717031))).map Grid.toRows)
private def box27686_31_gram2577_run0 : Option (Grid 12) := box27686_31_gram2577_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2577_run0_eq : (box27686_31_gram2576_left.bind (run row27686Orientation.signs 26 0x61a5a273a653a341a940974043a76352a341984084a743a75273217380736372a051a34150314031327043a787a3a37153717031)) = box27686_31_gram2577_run0 := by decide +kernel

private theorem box27686_31_gram2577_run : box27686_31_gram2576_left.bind (run row27686Orientation.signs 26 0x61a5a273a653a341a940974043a76352a341984084a743a75273217380736372a051a34150314031327043a787a3a37153717031) = box27686_31_gram2577_run0 :=
  box27686_31_gram2577_run0_eq

private def box27686_31_gram2577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2577_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2577_left : Option (Grid 12) := box27686_31_gram2577_leftRows.map Grid.ofRows
private theorem box27686_31_gram2577_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2577_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2577_left := by decide +kernel

private def box27686_31_gram2577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2577_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2577_right : Option (Grid 12) := box27686_31_gram2577_rightRows.map Grid.ofRows
private theorem box27686_31_gram2577_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2577_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2577_right := by decide +kernel

private def box27686_31_gram2578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2577_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a5967587a38193987382739143904396719571a3414031a621762132a09740914043a761a587a3a273914390437692a3414031a62192a032a0a94043a761a596a392a3a27375a182a1a471a051a341a621))).map Grid.toRows)
private def box27686_31_gram2578_run0 : Option (Grid 12) := box27686_31_gram2578_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2578_run0_eq : (box27686_31_gram2577_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a5967587a38193987382739143904396719571a3414031a621762132a09740914043a761a587a3a273914390437692a3414031a62192a032a0a94043a761a596a392a3a27375a182a1a471a051a341a621)) = box27686_31_gram2578_run0 := by decide +kernel

private def box27686_31_gram2578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2578_run0.bind (run row27686Orientation.signs 18 0x96b898b698739671862176219740914086b961a5967587a3819398738273914390439671))).map Grid.toRows)
private def box27686_31_gram2578_run32 : Option (Grid 12) := box27686_31_gram2578_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2578_run32_eq : (box27686_31_gram2578_run0.bind (run row27686Orientation.signs 18 0x96b898b698739671862176219740914086b961a5967587a3819398738273914390439671)) = box27686_31_gram2578_run32 := by decide +kernel

private theorem box27686_31_gram2578_run : box27686_31_gram2577_left.bind (run row27686Orientation.signs 50 0x96b898b698739671862176219740914086b961a5967587a38193987382739143904396719571a3414031a621762132a09740914043a761a587a3a273914390437692a3414031a62192a032a0a94043a761a596a392a3a27375a182a1a471a051a341a621) = box27686_31_gram2578_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x96b898b698739671862176219740914086b961a5967587a38193987382739143904396719571a3414031a621762132a09740914043a761a587a3a273914390437692a3414031a62192a032a0a94043a761a596a392a3a27375a182a1a471a051a341a621 box27686_31_gram2578_run0_eq (box27686_31_gram2578_run32_eq)

def box27686_31_gram2578 : Tree 12 := .close 50 0x96b898b698739671862176219740914086b961a5967587a38193987382739143904396719571a3414031a621762132a09740914043a761a587a3a273914390437692a3414031a62192a032a0a94043a761a596a392a3a27375a182a1a471a051a341a621
private theorem box27686_31_gram2578_checked : box27686_31_gram2578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2577_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2578_run (by decide +kernel)

private def box27686_31_gram2579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2577_right.bind (run row27686Orientation.signs 32 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571a051a34150314031a62176219740914043a761a587a3a2739143904376925371a3414031a62192a032a043a761a596a392a3a273a073a65375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2579_run0 : Option (Grid 12) := box27686_31_gram2579_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2579_run0_eq : (box27686_31_gram2577_right.bind (run row27686Orientation.signs 32 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571a051a34150314031a62176219740914043a761a587a3a2739143904376925371a3414031a62192a032a043a761a596a392a3a273a073a65375a1a471a051a341)) = box27686_31_gram2579_run0 := by decide +kernel

private def box27686_31_gram2579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2579_run0.bind (run row27686Orientation.signs 26 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571))).map Grid.toRows)
private def box27686_31_gram2579_run32 : Option (Grid 12) := box27686_31_gram2579_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2579_run32_eq : (box27686_31_gram2579_run0.bind (run row27686Orientation.signs 26 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571)) = box27686_31_gram2579_run32 := by decide +kernel

private theorem box27686_31_gram2579_run : box27686_31_gram2577_right.bind (run row27686Orientation.signs 58 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571a051a34150314031a62176219740914043a761a587a3a2739143904376925371a3414031a62192a032a043a761a596a392a3a273a073a65375a1a471a051a341) = box27686_31_gram2579_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571a051a34150314031a62176219740914043a761a587a3a2739143904376925371a3414031a62192a032a043a761a596a392a3a273a073a65375a1a471a051a341 box27686_31_gram2579_run0_eq (box27686_31_gram2579_run32_eq)

def box27686_31_gram2579 : Tree 12 := .close 58 0x5296527396b898b692a39873a273967195718621762192a032a0a940974086b961a5967587a38193987382739143904396719571a051a34150314031a62176219740914043a761a587a3a2739143904376925371a3414031a62192a032a043a761a596a392a3a273a073a65375a1a471a051a341
private theorem box27686_31_gram2579_checked : box27686_31_gram2579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2577_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2579_run (by decide +kernel)

def box27686_31_gram2577 : Tree 12 := .split 26 0x61a5a273a653a341a940974043a76352a341984084a743a75273217380736372a051a34150314031327043a787a3a37153717031 1 10 (148073848626440) box27686_31_gram2578 box27686_31_gram2579
private theorem box27686_31_gram2577_checked : box27686_31_gram2577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2576_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2577_run box27686_31_gram2577_left_eq box27686_31_gram2577_right_eq box27686_31_gram2578_checked box27686_31_gram2579_checked

private def box27686_31_gram2580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2576_right.bind (run row27686Orientation.signs 18 0x984084a743a787a321738073765390436372a34150314031327087a36371537143717031))).map Grid.toRows)
private def box27686_31_gram2580_run0 : Option (Grid 12) := box27686_31_gram2580_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2580_run0_eq : (box27686_31_gram2576_right.bind (run row27686Orientation.signs 18 0x984084a743a787a321738073765390436372a34150314031327087a36371537143717031)) = box27686_31_gram2580_run0 := by decide +kernel

private theorem box27686_31_gram2580_run : box27686_31_gram2576_right.bind (run row27686Orientation.signs 18 0x984084a743a787a321738073765390436372a34150314031327087a36371537143717031) = box27686_31_gram2580_run0 :=
  box27686_31_gram2580_run0_eq

private def box27686_31_gram2580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2580_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2580_left : Option (Grid 12) := box27686_31_gram2580_leftRows.map Grid.ofRows
private theorem box27686_31_gram2580_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2580_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2580_left := by decide +kernel

private def box27686_31_gram2580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2580_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2580_right : Option (Grid 12) := box27686_31_gram2580_rightRows.map Grid.ofRows
private theorem box27686_31_gram2580_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2580_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2580_right := by decide +kernel

private def box27686_31_gram2581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2580_left.bind (run row27686Orientation.signs 32 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352a051a34150314031a62132a0a940974043a761a587a396a392a3a2735273a073a653904363525371a341403132a0a94043a7a675527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2581_run0 : Option (Grid 12) := box27686_31_gram2581_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2581_run0_eq : (box27686_31_gram2580_left.bind (run row27686Orientation.signs 32 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352a051a34150314031a62132a0a940974043a761a587a396a392a3a2735273a073a653904363525371a341403132a0a94043a7a675527375a182a1a471a051a341)) = box27686_31_gram2581_run0 := by decide +kernel

private def box27686_31_gram2581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2581_run0.bind (run row27686Orientation.signs 30 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352))).map Grid.toRows)
private def box27686_31_gram2581_run32 : Option (Grid 12) := box27686_31_gram2581_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2581_run32_eq : (box27686_31_gram2581_run0.bind (run row27686Orientation.signs 30 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352)) = box27686_31_gram2581_run32 := by decide +kernel

private theorem box27686_31_gram2581_run : box27686_31_gram2580_left.bind (run row27686Orientation.signs 62 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352a051a34150314031a62132a0a940974043a761a587a396a392a3a2735273a073a653904363525371a341403132a0a94043a7a675527375a182a1a471a051a341) = box27686_31_gram2581_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352a051a34150314031a62132a0a940974043a761a587a396a392a3a2735273a073a653904363525371a341403132a0a94043a7a675527375a182a1a471a051a341 box27686_31_gram2581_run0_eq (box27686_31_gram2581_run32_eq)

def box27686_31_gram2581 : Tree 12 := .close 62 0x52969671957196b898b661a592a39873527391439671a6218621762192a032a0a940974086b943a761a587a396a38193987382739143904376926352a051a34150314031a62132a0a940974043a761a587a396a392a3a2735273a073a653904363525371a341403132a0a94043a7a675527375a182a1a471a051a341
private theorem box27686_31_gram2581_checked : box27686_31_gram2581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2580_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2581_run (by decide +kernel)

private def box27686_31_gram2582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2580_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b961a581939873827391439671a621762132a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a65363525371a34132a043a7527375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2582_run0 : Option (Grid 12) := box27686_31_gram2582_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2582_run0_eq : (box27686_31_gram2580_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b961a581939873827391439671a621762132a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a65363525371a34132a043a7527375a1a471a051a341)) = box27686_31_gram2582_run0 := by decide +kernel

private def box27686_31_gram2582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2582_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621762186b961a58193987382739143))).map Grid.toRows)
private def box27686_31_gram2582_run32 : Option (Grid 12) := box27686_31_gram2582_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2582_run32_eq : (box27686_31_gram2582_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621762186b961a58193987382739143)) = box27686_31_gram2582_run32 := by decide +kernel

private theorem box27686_31_gram2582_run : box27686_31_gram2580_right.bind (run row27686Orientation.signs 44 0x86b996b898b696718621762186b961a581939873827391439671a621762132a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a65363525371a34132a043a7527375a1a471a051a341) = box27686_31_gram2582_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696718621762186b961a581939873827391439671a621762132a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a65363525371a34132a043a7527375a1a471a051a341 box27686_31_gram2582_run0_eq (box27686_31_gram2582_run32_eq)

def box27686_31_gram2582 : Tree 12 := .close 44 0x86b996b898b696718621762186b961a581939873827391439671a621762132a0974043a761a587a3a27391439043a051a34150314031a62132a043a761a5a273a073a65363525371a34132a043a7527375a1a471a051a341
private theorem box27686_31_gram2582_checked : box27686_31_gram2582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2580_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2582_run (by decide +kernel)

def box27686_31_gram2580 : Tree 12 := .split 18 0x984084a743a787a321738073765390436372a34150314031327087a36371537143717031 1 10 (148073848626440) box27686_31_gram2581 box27686_31_gram2582
private theorem box27686_31_gram2580_checked : box27686_31_gram2580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2576_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2580_run box27686_31_gram2580_left_eq box27686_31_gram2580_right_eq box27686_31_gram2581_checked box27686_31_gram2582_checked

def box27686_31_gram2576 : Tree 12 := .split 7 0xa675507375a1a471a37163719731 3 7 (51527598439919) box27686_31_gram2577 box27686_31_gram2580
private theorem box27686_31_gram2576_checked : box27686_31_gram2576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2568_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2576_run box27686_31_gram2576_left_eq box27686_31_gram2576_right_eq box27686_31_gram2577_checked box27686_31_gram2580_checked

def box27686_31_gram2568 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram2569 box27686_31_gram2576
theorem box27686_31_gram2568_checked : box27686_31_gram2568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2567_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2568_run box27686_31_gram2568_left_eq box27686_31_gram2568_right_eq box27686_31_gram2569_checked box27686_31_gram2576_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
