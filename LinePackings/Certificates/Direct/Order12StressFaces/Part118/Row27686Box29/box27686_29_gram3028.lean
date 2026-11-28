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
private def box27686_29_gram3028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3012_right.bind (run row27686Orientation.signs 32 0xb740213063203210b098b197b084b793b083a9809830b398b783978370838173a07380739143904387a1602184904390983043a7a38784738173807387a187a282a1a371a2714031213082734371327187317031))).map Grid.toRows)
private def box27686_29_gram3028_run0 : Option (Grid 12) := box27686_29_gram3028_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3028_run0_eq : (box27686_29_gram3012_right.bind (run row27686Orientation.signs 32 0xb740213063203210b098b197b084b793b083a9809830b398b783978370838173a07380739143904387a1602184904390983043a7a38784738173807387a187a282a1a371a2714031213082734371327187317031)) = box27686_29_gram3028_run0 := by decide +kernel

private def box27686_29_gram3028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3028_run0.bind (run row27686Orientation.signs 10 0xb740213063203210b098b197b084b793b083a980))).map Grid.toRows)
private def box27686_29_gram3028_run32 : Option (Grid 12) := box27686_29_gram3028_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3028_run32_eq : (box27686_29_gram3028_run0.bind (run row27686Orientation.signs 10 0xb740213063203210b098b197b084b793b083a980)) = box27686_29_gram3028_run32 := by decide +kernel

private theorem box27686_29_gram3028_run : box27686_29_gram3012_right.bind (run row27686Orientation.signs 42 0xb740213063203210b098b197b084b793b083a9809830b398b783978370838173a07380739143904387a1602184904390983043a7a38784738173807387a187a282a1a371a2714031213082734371327187317031) = box27686_29_gram3028_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb740213063203210b098b197b084b793b083a9809830b398b783978370838173a07380739143904387a1602184904390983043a7a38784738173807387a187a282a1a371a2714031213082734371327187317031 box27686_29_gram3028_run0_eq (box27686_29_gram3028_run32_eq)

private def box27686_29_gram3028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3028_run32 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram3028_left : Option (Grid 12) := box27686_29_gram3028_leftRows.map Grid.ofRows
private theorem box27686_29_gram3028_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3028_run32 0 0 1 10 (85577842500922) false = box27686_29_gram3028_left := by decide +kernel

private def box27686_29_gram3028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3028_run32 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram3028_right : Option (Grid 12) := box27686_29_gram3028_rightRows.map Grid.ofRows
private theorem box27686_29_gram3028_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3028_run32 0 0 1 10 (85577842500922) true = box27686_29_gram3028_right := by decide +kernel

private def box27686_29_gram3029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3028_left.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7a087a6758073b79276929672607287a175a1b781b281a971827197419831973187319231703192a0a980b197a087978391837183708381738073765387a175a1b781a081a971a271b180))).map Grid.toRows)
private def box27686_29_gram3029_run0 : Option (Grid 12) := box27686_29_gram3029_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3029_run0_eq : (box27686_29_gram3028_left.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7a087a6758073b79276929672607287a175a1b781b281a971827197419831973187319231703192a0a980b197a087978391837183708381738073765387a175a1b781a081a971a271b180)) = box27686_29_gram3029_run0 := by decide +kernel

private def box27686_29_gram3029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3029_run0.bind (run row27686Orientation.signs 10 0x862086b960a996b782a7a087a6758073b7927692))).map Grid.toRows)
private def box27686_29_gram3029_run32 : Option (Grid 12) := box27686_29_gram3029_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3029_run32_eq : (box27686_29_gram3029_run0.bind (run row27686Orientation.signs 10 0x862086b960a996b782a7a087a6758073b7927692)) = box27686_29_gram3029_run32 := by decide +kernel

private theorem box27686_29_gram3029_run : box27686_29_gram3028_left.bind (run row27686Orientation.signs 42 0x862086b960a996b782a7a087a6758073b79276929672607287a175a1b781b281a971827197419831973187319231703192a0a980b197a087978391837183708381738073765387a175a1b781a081a971a271b180) = box27686_29_gram3029_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862086b960a996b782a7a087a6758073b79276929672607287a175a1b781b281a971827197419831973187319231703192a0a980b197a087978391837183708381738073765387a175a1b781a081a971a271b180 box27686_29_gram3029_run0_eq (box27686_29_gram3029_run32_eq)

def box27686_29_gram3029 : Tree 12 := .close 42 0x862086b960a996b782a7a087a6758073b79276929672607287a175a1b781b281a971827197419831973187319231703192a0a980b197a087978391837183708381738073765387a175a1b781a081a971a271b180
private theorem box27686_29_gram3029_checked : box27686_29_gram3029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3028_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3029_run (by decide +kernel)

private def box27686_29_gram3030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3028_right.bind (run row27686Orientation.signs 32 0xb1979783b7814390b19791439043b79287a1b781b28192a04390a980b180b09843a7b197a38782738173a0738073904387a1b781a081a971a371a271923140314390))).map Grid.toRows)
private def box27686_29_gram3030_run0 : Option (Grid 12) := box27686_29_gram3030_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3030_run0_eq : (box27686_29_gram3028_right.bind (run row27686Orientation.signs 32 0xb1979783b7814390b19791439043b79287a1b781b28192a04390a980b180b09843a7b197a38782738173a0738073904387a1b781a081a971a371a271923140314390)) = box27686_29_gram3030_run0 := by decide +kernel

private def box27686_29_gram3030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3030_run0.bind (run row27686Orientation.signs 1 0xb197))).map Grid.toRows)
private def box27686_29_gram3030_run32 : Option (Grid 12) := box27686_29_gram3030_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3030_run32_eq : (box27686_29_gram3030_run0.bind (run row27686Orientation.signs 1 0xb197)) = box27686_29_gram3030_run32 := by decide +kernel

private theorem box27686_29_gram3030_run : box27686_29_gram3028_right.bind (run row27686Orientation.signs 33 0xb1979783b7814390b19791439043b79287a1b781b28192a04390a980b180b09843a7b197a38782738173a0738073904387a1b781a081a971a371a271923140314390) = box27686_29_gram3030_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb1979783b7814390b19791439043b79287a1b781b28192a04390a980b180b09843a7b197a38782738173a0738073904387a1b781a081a971a371a271923140314390 box27686_29_gram3030_run0_eq (box27686_29_gram3030_run32_eq)

private def box27686_29_gram3030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3030_run32 0 0 1 7 (-40506739285598) false).map Grid.toRows)
private def box27686_29_gram3030_left : Option (Grid 12) := box27686_29_gram3030_leftRows.map Grid.ofRows
private theorem box27686_29_gram3030_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3030_run32 0 0 1 7 (-40506739285598) false = box27686_29_gram3030_left := by decide +kernel

private def box27686_29_gram3030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3030_run32 0 0 1 7 (-40506739285598) true).map Grid.toRows)
private def box27686_29_gram3030_right : Option (Grid 12) := box27686_29_gram3030_rightRows.map Grid.ofRows
private theorem box27686_29_gram3030_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3030_run32 0 0 1 7 (-40506739285598) true = box27686_29_gram3030_right := by decide +kernel

private def box27686_29_gram3031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3030_left.bind (run row27686Orientation.signs 22 0xb265b56252a1b281b57182715271b721218082a7b1979783918371838173807387a175a1b781b28197318731))).map Grid.toRows)
private def box27686_29_gram3031_run0 : Option (Grid 12) := box27686_29_gram3031_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3031_run0_eq : (box27686_29_gram3030_left.bind (run row27686Orientation.signs 22 0xb265b56252a1b281b57182715271b721218082a7b1979783918371838173807387a175a1b781b28197318731)) = box27686_29_gram3031_run0 := by decide +kernel

private theorem box27686_29_gram3031_run : box27686_29_gram3030_left.bind (run row27686Orientation.signs 22 0xb265b56252a1b281b57182715271b721218082a7b1979783918371838173807387a175a1b781b28197318731) = box27686_29_gram3031_run0 :=
  box27686_29_gram3031_run0_eq

def box27686_29_gram3031 : Tree 12 := .close 22 0xb265b56252a1b281b57182715271b721218082a7b1979783918371838173807387a175a1b781b28197318731
private theorem box27686_29_gram3031_checked : box27686_29_gram3031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3030_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3031_run (by decide +kernel)

private def box27686_29_gram3032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3030_right.bind (run row27686Orientation.signs 32 0x762176b961b7b19761759672b78197419731b721762192a0a9809830b197a0738073914390437692615275a152a1b781b281a3714371a27182719741973187317031))).map Grid.toRows)
private def box27686_29_gram3032_run0 : Option (Grid 12) := box27686_29_gram3032_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3032_run0_eq : (box27686_29_gram3030_right.bind (run row27686Orientation.signs 32 0x762176b961b7b19761759672b78197419731b721762192a0a9809830b197a0738073914390437692615275a152a1b781b281a3714371a27182719741973187317031)) = box27686_29_gram3032_run0 := by decide +kernel

private def box27686_29_gram3032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3032_run0.bind (run row27686Orientation.signs 1 0x7621))).map Grid.toRows)
private def box27686_29_gram3032_run32 : Option (Grid 12) := box27686_29_gram3032_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3032_run32_eq : (box27686_29_gram3032_run0.bind (run row27686Orientation.signs 1 0x7621)) = box27686_29_gram3032_run32 := by decide +kernel

private theorem box27686_29_gram3032_run : box27686_29_gram3030_right.bind (run row27686Orientation.signs 33 0x762176b961b7b19761759672b78197419731b721762192a0a9809830b197a0738073914390437692615275a152a1b781b281a3714371a27182719741973187317031) = box27686_29_gram3032_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x762176b961b7b19761759672b78197419731b721762192a0a9809830b197a0738073914390437692615275a152a1b781b281a3714371a27182719741973187317031 box27686_29_gram3032_run0_eq (box27686_29_gram3032_run32_eq)

def box27686_29_gram3032 : Tree 12 := .close 33 0x762176b961b7b19761759672b78197419731b721762192a0a9809830b197a0738073914390437692615275a152a1b781b281a3714371a27182719741973187317031
private theorem box27686_29_gram3032_checked : box27686_29_gram3032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3030_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3032_run (by decide +kernel)

def box27686_29_gram3030 : Tree 12 := .split 33 0xb1979783b7814390b19791439043b79287a1b781b28192a04390a980b180b09843a7b197a38782738173a0738073904387a1b781a081a971a371a271923140314390 1 7 (-40506739285598) box27686_29_gram3031 box27686_29_gram3032
private theorem box27686_29_gram3030_checked : box27686_29_gram3030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3028_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3030_run box27686_29_gram3030_left_eq box27686_29_gram3030_right_eq box27686_29_gram3031_checked box27686_29_gram3032_checked

def box27686_29_gram3028 : Tree 12 := .split 42 0xb740213063203210b098b197b084b793b083a9809830b398b783978370838173a07380739143904387a1602184904390983043a7a38784738173807387a187a282a1a371a2714031213082734371327187317031 1 10 (85577842500922) box27686_29_gram3029 box27686_29_gram3030
theorem box27686_29_gram3028_checked : box27686_29_gram3028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3012_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3028_run box27686_29_gram3028_left_eq box27686_29_gram3028_right_eq box27686_29_gram3029_checked box27686_29_gram3030_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
